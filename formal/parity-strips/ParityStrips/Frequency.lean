import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
open Finset Polynomial
noncomputable section
namespace ParityStrips
abbrev Bit := ZMod 2
abbrev K := AlgebraicClosure Bit
abbrev bit : Bit →+* K := algebraMap Bit K
abbrev F (n : ℕ) : K →+* K := iterateFrobenius K 2 n

theorem bits (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

theorem Fbit (i : ℕ) (b : Bit) : F i (bit b) = bit b := by
  rcases bits b with rfl | rfl <;> simp

def wave (y : K) (n : ℕ) := y^n + (y^n)⁻¹
def freq (y : K) := y + y⁻¹

variable {w : ℕ} {y : K}

theorem primitive (hw : 0 < w) : ∃ y : K, IsPrimitiveRoot y (2^w+1) := by
  have : NeZero ((↑(2^w+1 : ℕ)) : K) :=
    ⟨by simp [CharTwo.two_eq_zero, zero_pow (ne_of_gt hw)]⟩
  exact HasEnoughRootsOfUnity.prim

theorem wave_zero (hy : IsPrimitiveRoot y (2^w+1)) (n : ℕ) :
    wave y n = 0 ↔ 2^w+1 ∣ n := by
  have hn := pow_ne_zero n (hy.ne_zero (Nat.succ_ne_zero _))
  rw [← hy.pow_eq_one_iff_dvd, wave, CharTwo.add_eq_zero]
  constructor
  · intro h
    apply CharTwo.add_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [CharTwo.add_sq, one_pow, sq, show y^n * y^n = 1 by nth_rw 1 [h]; exact inv_mul_cancel₀ hn, CharTwo.add_self_eq_zero]
  · intro h; rw [h, inv_one]

theorem wave_step (h : y ≠ 0) (n : ℕ) :
    wave y n + freq y * wave y (n+1) = wave y (n+2) := by
  have e : freq y * wave y (n+1) = wave y n + wave y (n+2) := by
    simp only [freq, wave, pow_succ]
    have := pow_ne_zero n h
    field_simp
    ring
  rw [e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem freq_fixed (hy : IsPrimitiveRoot y (2^w+1)) : F w (freq y) = freq y := by
  have e : y^(2^w) = y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hy.pow_eq_one]
  simp only [freq, map_add, map_inv₀, F, iterateFrobenius_def, e, inv_inv, add_comm]

theorem freq_distinct (hy : IsPrimitiveRoot y (2^w+1)) :
    Function.Injective (fun i : Fin w => F i.val (freq y)) := by
  intro i j h
  let a := y^(2^i.val)
  let b := y^(2^j.val)
  have hn := hy.ne_zero (Nat.succ_ne_zero _)
  have ha : a ≠ 0 := pow_ne_zero _ hn
  have hb : b ≠ 0 := pow_ne_zero _ hn
  simp only [freq, map_add, map_inv₀, F, iterateFrobenius_def] at h
  change a + a⁻¹ = b + b⁻¹ at h
  have e : (a - b) * (a*b - 1) = 0 := by
    field_simp at h
    linear_combination h
  have bound (k : Fin w) : 2^k.val + 2^k.val ≤ 2^w := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) k.isLt
  have hi := bound i
  have hj := bound j
  rcases mul_eq_zero.mp e with e|e
  · have he := hy.pow_inj (i := 2^i.val) (j := 2^j.val) (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hi))
      (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hj)) (sub_eq_zero.mp e)
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) he)
  · have he := sub_eq_zero.mp e
    change y^(2^i.val)*y^(2^j.val) = 1 at he
    rw [← pow_add, hy.pow_eq_one_iff_dvd] at he
    have := Nat.le_of_dvd (by positivity) he
    omega

theorem short_poly (hy : IsPrimitiveRoot y (2^w+1))
    (p : Bit[X]) (hd : p.natDegree < w) (hp : aeval (freq y) p = 0) : p = 0 := by
  apply Polynomial.map_injective bit bit.injective
  rw [Polynomial.map_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (freq_distinct hy)
  · intro i
    let f : K →ₐ[Bit] K := { F i.val with commutes' := Fbit i.val }
    rw [eval_map_algebraMap]
    change aeval (f (freq y)) p = 0
    rw [aeval_algHom_apply, hp, map_zero]
  · simpa using (natDegree_map_le.trans_lt hd : (p.map bit).natDegree < w)

end ParityStrips
