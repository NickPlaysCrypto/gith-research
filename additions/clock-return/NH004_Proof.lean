import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem fixed_readout_step (phase drift : ℝ) (w : ℕ → ℤ)
    (h : ∀ n : ℕ, |phase + n * drift - (w n : ℝ)| < 1 / 4) :
    ∃ z : ℤ, drift = z := by
  let z := w 1 - w 0
  have near (n : ℕ) : |drift - ((w (n+1) - w n : ℤ) : ℝ)| < 1/2 := by
    have h1 := abs_lt.mp (h (n+1))
    have h0 := abs_lt.mp (h n)
    push_cast at *
    apply abs_lt.mpr
    constructor <;> linarith
  have diff (n : ℕ) : w (n+1) - w n = z := by
    have hn := abs_lt.mp (near n)
    have hz : |drift - (z : ℝ)| < 1/2 := by simpa [z] using near 0
    have hz' := abs_lt.mp hz
    have lo : (z : ℝ) - 1 < ((w (n+1) - w n : ℤ) : ℝ) := by linarith
    have hi : ((w (n+1) - w n : ℤ) : ℝ) < (z : ℝ) + 1 := by linarith
    have l : z - 1 < w (n+1) - w n := by exact_mod_cast lo
    have u : w (n+1) - w n < z + 1 := by exact_mod_cast hi
    omega
  have affine (n : ℕ) : (w n : ℝ) = w 0 + n * (z : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have d : (w (n+1) : ℝ) - w n = z := by exact_mod_cast diff n
      push_cast
      linarith
  refine ⟨z, ?_⟩
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |drift - (z : ℝ)|)
  have big := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hn
  have small : |(n : ℝ) * (drift - (z : ℝ))| < 1 := by
    have a := abs_lt.mp (h n)
    rw [affine n] at a
    have b := abs_lt.mp (h 0)
    simp only [Nat.cast_zero, zero_mul, add_zero] at b
    apply abs_lt.mpr
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at small
  exact (not_lt_of_ge big.le) small

theorem finite_phase_return {S : Type} [Fintype S]
    (state : ℕ → S) (readout : S → ℝ) (phase drift : ℝ) (w : ℕ → ℤ)
    (next : ∀ i j, state i = state j → state (i+1) = state (j+1))
    (fit : ∀ n : ℕ, |phase + n * drift - readout (state n) - (w n : ℝ)| < 1 / 4) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card S ∧ ∃ z : ℤ, (k : ℝ) * drift = z := by
  obtain ⟨a,b,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => state i.val) (by simp)
  change state a.val = state b.val at same
  have neq : a.val ≠ b.val := fun h => ne (Fin.ext h)
  obtain ⟨i,k,hk,hle,cycle⟩ :
      ∃ i k : ℕ, 0 < k ∧ k ≤ Fintype.card S ∧ state (i+k) = state i := by
    rcases lt_or_gt_of_ne neq with h|h
    · refine ⟨a.val,b.val-a.val,by omega,by omega,?_⟩
      rw [Nat.add_sub_of_le h.le, same]
    · refine ⟨b.val,a.val-b.val,by omega,by omega,?_⟩
      rw [Nat.add_sub_of_le h.le, same]
  have shift (j : ℕ) : state (i+k+j) = state (i+j) := by
    induction j with
    | zero => exact cycle
    | succ j ih => exact next _ _ ih
  have rep (n : ℕ) : state (i+n*k) = state i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show i + (n+1)*k = i+k+n*k by ring, shift, ih]
  refine ⟨k,hk,hle,?_⟩
  apply fixed_readout_step (phase + i * drift - readout (state i)) (k * drift)
    (fun n => w (i+n*k))
  intro n
  have h := fit (i+n*k)
  rw [rep] at h
  push_cast at h
  rw [show phase + i * drift - readout (state i) + n * ((k : ℝ) * drift) =
    phase + ((i : ℝ) + n * (k : ℝ)) * drift - readout (state i) by ring]
  exact h

end PhysicsLab.NestedHorizons
