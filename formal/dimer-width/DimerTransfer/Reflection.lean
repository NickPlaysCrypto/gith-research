import DimerTransfer.Core
import Mathlib.Data.Fintype.Prod

/-! A folded transfer on pairs of half states. The trial is a sum of outer
products. Only the final contraction inequality is needed from the search. -/
noncomputable section
open Finset
namespace DimerTransfer

variable {ι σ κ β γ : Type*} [Fintype ι] [Fintype σ] [Fintype κ] [Fintype β] [Fintype γ]

def mix (w : β → ℝ) (x : β → ι → ℝ) (i : ι) : ℝ := ∑ b, w b * x b i

def outer (x : ι → ℝ) (i : ι × ι) : ℝ := x i.1 * x i.2

def trial (U : κ → ι → ℝ) : ι × ι → ℝ := mix (fun _ => 1) (fun a => outer (U a))

def reflected (w : σ → ℝ) (K : σ → ι → ι → ℝ) (i j : ι × ι) : ℝ :=
  ∑ s, w s * (K s i.1 j.1 * K s i.2 j.2)

def cross (U V : κ → ι → ℝ) : ℝ := ∑ a, ∑ b, dot (U a) (V b) ^ 2

def imageCols (K : σ → ι → ι → ℝ) (U : κ → ι → ℝ) (s : σ) (a : κ) :=
  op (K s) (U a)

def numerator (w : σ → ℝ) (K : σ → ι → ι → ℝ) (U : κ → ι → ℝ) : ℝ :=
  ∑ s, ∑ t, w s * w t * cross (imageCols K U s) (imageCols K U t)

lemma mix_dot (w : β → ℝ) (x : β → ι → ℝ) (v : ι → ℝ) :
    dot (mix w x) v = ∑ b, w b * dot (x b) v := by
  simp only [dot, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma dot_mix (v : ι → ℝ) (w : β → ℝ) (x : β → ι → ℝ) :
    dot v (mix w x) = ∑ b, w b * dot v (x b) := by
  simp only [dot, mix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma pair_mix (w : β → ℝ) (x : β → ι → ℝ) (z : γ → ℝ) (y : γ → ι → ℝ) :
    dot (mix w x) (mix z y) = ∑ b, ∑ c, w b * z c * dot (x b) (y c) := by
  rw [mix_dot]
  simp only [dot_mix, mul_sum, mul_assoc]

lemma outer_dot (x y : ι → ℝ) : dot (outer x) (outer y) = dot x y ^ 2 := by
  rw [dot, Fintype.sum_prod_type]
  simp only [outer, dot, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem trial_dot (U V : κ → ι → ℝ) : dot (trial U) (trial V) = cross U V := by
  simp only [trial, pair_mix, one_mul, outer_dot, cross]

omit [Fintype ι] in
theorem reflected_symmetric (w : σ → ℝ) {K : σ → ι → ι → ℝ} (h : ∀ s, symmetric (K s)) :
    symmetric (reflected w K) := by
  intro i j
  refine sum_congr rfl fun s _ => ?_
  rw [h s i.1 j.1, h s i.2 j.2]

lemma reflected_outer (w : σ → ℝ) (K : σ → ι → ι → ℝ) (x : ι → ℝ) :
    op (reflected w K) (outer x) = mix w (fun s => outer (op (K s) x)) := by
  funext i
  simp only [op, reflected, sum_mul, mix]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [outer, op, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem reflected_trial (w : σ → ℝ) (K : σ → ι → ι → ℝ) (U : κ → ι → ℝ) :
    op (reflected w K) (trial U) = mix w (fun s => trial (imageCols K U s)) := by
  funext i
  calc
    _ = ∑ a, op (reflected w K) (outer (U a)) i := by
      simp only [op, trial, mix, one_mul, mul_sum]
      rw [sum_comm]
    _ = _ := by
      simp only [reflected_outer, mix, trial, imageCols, one_mul, mul_sum]
      rw [sum_comm]

theorem second_moment (w : σ → ℝ) (K : σ → ι → ι → ℝ) (U : κ → ι → ℝ) :
    dot (op (reflected w K) (trial U)) (op (reflected w K) (trial U)) = numerator w K U := by
  simp only [reflected_trial, pair_mix, trial_dot, numerator]

/-- From all ordered contractions to every even-length periodic lower bound. -/
theorem reflected_trace (w : σ → ℝ) {K : σ → ι → ι → ℝ} (h : ∀ s, symmetric (K s))
    (U : κ → ι → ℝ) (hU : 0 < cross U U) {p : ℝ}
    (cert : p^2 * cross U U ≤ numerator w K U) (n : ℕ) :
    p^(2*n) ≤ periodic (reflected w K) (2*n) := by
  have hs := reflected_symmetric w h
  rw [pow_mul]
  apply cut hs (trial U) 0 n (sq_nonneg p)
  · change 0 < dot (trial U) (trial U)
    rwa [trial_dot]
  · have g := orbit_gram hs (trial U) 1 1
    change dot (op (reflected w K) (trial U)) (op (reflected w K) (trial U)) =
      moment (reflected w K) (trial U) 2 at g
    rw [second_moment] at g
    change p^2 * dot (trial U) (trial U) ≤ moment (reflected w K) (trial U) 2
    rwa [← g, trial_dot]

end DimerTransfer
