import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Base-512 evaluation of 70 coefficients. The packing lemmas are adapted
from Deviation.lean, and the signed difference from Tails.lean. -/
namespace SignedCover
open PowerSeries
abbrev PS := PowerSeries ℤ
noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

noncomputable def val (f : PowerSeries ℤ) (d : ℕ) : ℤ :=
  Polynomial.eval 512 (trunc d f)

lemma val_succ (f : PowerSeries ℤ) (d : ℕ) :
    val f (d+1) = val f d + 512^d * coeff d f := by
  simp [val,trunc_succ, mul_comm]

@[simp] lemma val_zero (f : PowerSeries ℤ) : val f 0 = 0 := by simp [val]

/-- Packing is multiplicative up to the requested precision. -/
lemma val_mul (f g : PowerSeries ℤ) (d : ℕ) :
    val f d * val g d ≡ val (f*g) d [ZMOD 512^d] := by
  have hdiv : Polynomial.X^d ∣ trunc d (f*g) - trunc d f * trunc d g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, ← trunc_trunc_mul_trunc, coeff_trunc, if_pos hi,
      ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  rw [Int.modEq_iff_dvd]
  refine ⟨Polynomial.eval 512 q, ?_⟩
  have he := congrArg (Polynomial.eval (512 : ℤ)) hq
  simpa [val] using he

noncomputable def window (f : PS) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => coeff d f + 512 * window f (d+1) n

lemma val_window (f : PS) (n d : ℕ) :
    val f (d+n) = val f d + 512^d * window f d n := by
  induction n generalizing d with
  | zero => simp [window]
  | succ n ih =>
    rw [show d+n.succ = d+1+n by omega, ih, val_succ, window]
    ring

lemma packed (f : PS) (n : ℕ) : val f n = window f 0 n := by
  simpa using val_window f n 0

noncomputable def filterRow (s : ℤ) (k : ℕ) : Polynomial ℤ :=
  1 - Polynomial.C s * Polynomial.X^k

lemma cleared (k : ℕ) (hk : 0 < k) (a : ℕ → ℤ)
    (geo : ∀ j, k*j ≤ 69 → a j = a 1 ^ j) :
    trunc 70 (↑(filterRow (a 1) k) * signedFactor k a : PS) = 1 := by
  have formula (i : ℕ) :
      coeff i (↑(filterRow (a 1) k) * signedFactor k a : PS) =
        (if k ∣ i then a (i/k) else 0) -
          a 1 * (if k ≤ i then if k ∣ i-k then a ((i-k)/k) else 0 else 0) := by
    simp only [filterRow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,sub_mul,one_mul,
      mul_assoc,map_sub,coeff_C_mul,coeff_X_pow_mul',signedFactor,coeff_mk]
  ext i
  rw [coeff_trunc, Polynomial.coeff_one]
  by_cases hi : i < 70
  · rw [if_pos hi, formula]
    by_cases hd : k ∣ i
    · obtain ⟨j,rfl⟩ := hd
      cases j with
      | zero => simp [hk.ne',geo 0 (by simp)]
      | succ j =>
        have hh : k*(j+1)-k = k*j := by rw [Nat.mul_succ,Nat.add_sub_cancel]
        have hj : k*j ≤ 69 := by rw [Nat.mul_succ] at hi; omega
        have hpos : 0 < k*(j+1) := Nat.mul_pos hk (Nat.succ_pos _)
        rw [if_pos (dvd_mul_right k (j+1)), Nat.mul_div_cancel_left _ hk,
          if_pos (by rw [Nat.mul_succ]; omega : k ≤ k*(j+1)), hh,
          if_pos (dvd_mul_right k j),Nat.mul_div_cancel_left _ hk,
          geo (j+1) (by omega),geo j hj, pow_succ',sub_self,if_neg hpos.ne']
    · have hn : i ≠ 0 := fun e => hd (by rw [e]; exact dvd_zero _)
      rw [if_neg hd, if_neg hn]
      split
      · next h => simp [(Nat.dvd_sub_iff_left h (dvd_refl k)).not.mpr hd]
      · simp
  · rw [if_neg hi,if_neg (by omega : i ≠ 0)]

lemma geometric_inverse {k : ℕ} (hk : 0 < k) (hb : k ≤ 9) (a : ℕ → ℤ)
    (geo : ∀ j, k*j ≤ 69 → a j = a 1 ^ j) :
    (1 - a 1 * 512^k) * val (signedFactor k a) 70 ≡ 1 [ZMOD 512^70] := by
  have deg : (filterRow (a 1) k).natDegree < 70 := by
    apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
    apply max_lt
    · simp
    · apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
      rw [Polynomial.natDegree_X_pow]
      omega
  have h := val_mul (↑(filterRow (a 1) k)) (signedFactor k a) 70
  unfold val at *
  rw [trunc_coe_eq_self deg,cleared k hk a geo] at h
  simpa only [filterRow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X_pow] using h

end SignedCover
