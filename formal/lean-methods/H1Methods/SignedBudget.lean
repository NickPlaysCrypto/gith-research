import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bounding a signed response by a decreasing count ratio

A local inequality for unnormalized counts gives convergence and a
computable error bound. The response need not have increments of one sign.
-/

namespace H1Methods.SignedBudget

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {b : ℕ → ℝ} {c : ℝ}

theorem finite_variation (step : ∀ k, ‖x (k+1) - x k‖ ≤ b k - b (k+1)) (n m : ℕ) :
    ∑ i ∈ Finset.range m, ‖x (n+i+1) - x (n+i)‖ ≤ b n - b (n+m) := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, (b (n+i) - b (n+i+1)) :=
      Finset.sum_le_sum fun i _ => step (n+i)
    _ = _ := Finset.sum_range_sub' (fun i => b (n+i)) m

theorem tail (step : ∀ k, ‖x (k+1) - x k‖ ≤ b k - b (k+1)) (lo : ∀ k, c ≤ b k) (n : ℕ) :
    Summable (fun i => ‖x (n+i+1) - x (n+i)‖) ∧
    ∑' i, ‖x (n+i+1) - x (n+i)‖ ≤ b n - c := by
  have h (m : ℕ) : ∑ i ∈ Finset.range m, ‖x (n+i+1) - x (n+i)‖ ≤ b n - c :=
    (finite_variation step n m).trans (sub_le_sub_left (lo (n+m)) _)
  have hs := summable_of_sum_range_le (fun i => norm_nonneg (x (n+i+1) - x (n+i))) h
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

theorem converges [CompleteSpace E] (step : ∀ k, ‖x (k+1) - x k‖ ≤ b k - b (k+1))
    (lo : ∀ k, c ≤ b k) :
    ∃ L, Tendsto x atTop (𝓝 L) ∧ ∀ n, ‖L - x n‖ ≤ b n - c := by
  have aux (n : ℕ) : ∃ L, Tendsto x atTop (𝓝 L) ∧ ‖L - x n‖ ≤ b n - c := by
    obtain ⟨hs, hb⟩ := tail step lo n
    let t := ∑' i, (x (n+i+1) - x (n+i))
    refine ⟨t + x n, ?_, ?_⟩
    · have h := hs.of_norm.hasSum.tendsto_sum_nat.add_const (x n)
      apply (tendsto_add_atTop_iff_nat n).mp
      convert h using 1
      funext m
      rw [show (∑ i ∈ Finset.range m, (x (n+i+1) - x (n+i))) = x (n+m) - x n from
        Finset.sum_range_sub (fun i => x (n+i)) m, sub_add_cancel, Nat.add_comm m n]
    · rw [add_sub_cancel_right]
      exact (norm_tsum_le_tsum_norm hs).trans hb
  obtain ⟨L, hL, _⟩ := aux 0
  refine ⟨L, hL, fun n => ?_⟩
  obtain ⟨M, hM, h⟩ := aux n
  rwa [tendsto_nhds_unique hL hM]

/-- Four nonnegative port correlations suffice, including a possible coincident port. -/
theorem ports {a r l d f : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hd : 0 ≤ d) (hf : 0 < f) :
    ‖(r - l) / f‖ ≤ (a + r + l + d) / f := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hf]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hf.le

/-- Check the local budget directly on counts g and signed numerators u. -/
theorem count_step {a b d u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |v*a - u*b| ≤ b^2 - a*d) :
    ‖v/b - u/a‖ ≤ b/a - d/b := by
  rw [Real.norm_eq_abs, div_sub_div _ _ hb.ne' ha.ne', abs_div, abs_of_pos (mul_pos hb ha)]
  apply (div_le_iff₀ (mul_pos hb ha)).mpr
  rw [mul_comm b u]
  refine h.trans_eq ?_
  field_simp

theorem count_limit (g u : ℕ → ℝ) (hg : ∀ k, 0 < g k)
    (h : ∀ k, |u (k+1)*g k - u k*g (k+1)| ≤ g (k+1)^2 - g k*g (k+2))
    (lo : ∀ k, c ≤ g (k+1) / g k) :
    ∃ L, Tendsto (fun k => u k / g k) atTop (𝓝 L) ∧
      ∀ n, ‖L - u n / g n‖ ≤ g (n+1) / g n - c :=
  converges (x := fun k => u k / g k) (b := fun k => g (k+1) / g k)
    (fun k => count_step (hg k) (hg (k+1)) (h k)) lo

end H1Methods.SignedBudget
