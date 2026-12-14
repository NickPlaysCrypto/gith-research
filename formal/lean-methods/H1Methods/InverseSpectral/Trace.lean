import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Recovering edge products by labelled matrix perturbations

The mixed difference of four fourth moments isolates walks that use both
probes. For two mutually annihilating probes only alternating terms survive.
All formulas are cleared identities. Inferring the square of an entry from a
measurement requires cancellation of the scalar factor in the given ring.
-/

namespace H1Methods.InverseSpectral.Trace

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Polarization of the second trace moment, at any base point. -/
theorem mixed_square (B U V : Matrix ι ι R) :
    trace ((B + U + V) ^ 2) - trace ((B + U) ^ 2) - trace ((B + V) ^ 2) +
      trace (B ^ 2) = 2 * trace (U * V) := by
  simp only [sq, add_mul, mul_add, trace_add]
  rw [trace_mul_comm V U]
  ring

/-- Two mutually annihilating perturbations select a cyclic product. -/
theorem mixed_fourth (A P Q : Matrix ι ι R) (hpq : P * Q = 0) (hqp : Q * P = 0) :
    trace ((A + P + Q) ^ 4) - trace ((A + P) ^ 4) - trace ((A + Q) ^ 4) +
      trace (A ^ 4) = 4 * trace (P * A * Q * A) := by
  let U := A * P + P * (A + P)
  let V := (A + Q) * Q + Q * A
  have hP : (A + P) ^ 2 = A ^ 2 + U := by
    simp only [U, sq, add_mul, mul_add]
    abel
  have hQ : (A + Q) ^ 2 = A ^ 2 + V := by
    simp only [V, sq, add_mul, mul_add]
    abel
  have hPQ : (A + P + Q) ^ 2 = A ^ 2 + U + V := by
    simp only [U, V, sq, add_mul, mul_add, hpq, hqp]
    abel
  have hmid : trace (P * (A + P) * ((A + Q) * Q)) = 0 := by
    rw [← mul_assoc, trace_mul_cycle, ← mul_assoc, hqp, zero_mul, zero_mul, trace_zero]
  have hleft : trace (A * P * ((A + Q) * Q)) = trace (P * A * Q * A) := by
    rw [mul_assoc A P, ← mul_assoc P, mul_add P A Q, hpq, add_zero, trace_mul_comm]
  have hright : P * (A + P) * (Q * A) = P * A * Q * A := by
    rw [mul_assoc P, ← mul_assoc (A + P), add_mul A P Q, hpq, add_zero,
      ← mul_assoc P, ← mul_assoc P]
  have hzero : A * P * (Q * A) = 0 := by
    rw [mul_assoc, ← mul_assoc P, hpq, zero_mul, mul_zero]
  have hUV : trace (U * V) = 2 * trace (P * A * Q * A) := by
    unfold U V
    rw [add_mul, mul_add, mul_add (P * (A + P)), trace_add, trace_add, trace_add,
      hmid, hleft, hright, hzero, trace_zero]
    ring
  simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hPQ, hP, hQ]
  rw [mixed_square, hUV]
  ring

/-- Two known sites recover the product of the two directed entries. -/
theorem pair_product (A : Matrix ι ι R) {i j : ι} (hij : i ≠ j) (t s : R) :
    trace ((A + single i i t + single j j s) ^ 4) -
      trace ((A + single i i t) ^ 4) - trace ((A + single j j s) ^ 4) + trace (A ^ 4) =
      4 * t * s * A i j * A j i := by
  rw [mixed_fourth A _ _ (single_mul_single_of_ne t i i j hij s)
    (single_mul_single_of_ne s j j i hij.symm t), single_mul_mul_single,
    trace_single_mul, smul_eq_mul]
  ring

/-- Symmetric weights give the squared edge, including an arbitrary diagonal. -/
theorem pair_square (A : Matrix ι ι R) (hs : A.IsSymm) {i j : ι} (hij : i ≠ j) (t s : R) :
    trace ((A + single i i t + single j j s) ^ 4) -
      trace ((A + single i i t) ^ 4) - trace ((A + single j j s) ^ 4) + trace (A ^ 4) =
      4 * t * s * (A i j) ^ 2 := by
  rw [pair_product A hij, hs.apply i j]
  ring

/-- Disjoint weighted masks measure the sum of products across the cut. -/
theorem block_product (A : Matrix ι ι R) (f g : ι → R) (h : ∀ i, f i * g i = 0) :
    trace ((A + diagonal f + diagonal g) ^ 4) -
      trace ((A + diagonal f) ^ 4) - trace ((A + diagonal g) ^ 4) + trace (A ^ 4) =
      4 * ∑ i, ∑ j, f i * g j * A i j * A j i := by
  have hfg : diagonal f * diagonal g = 0 := by
    simp only [diagonal_mul_diagonal, h, diagonal_zero]
  rw [mixed_fourth A _ _ hfg ((commute_diagonal g f).eq.trans hfg)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal, diagonal_mul]
  ring

/-- A symmetric cut observation yields a weighted sum of squares. -/
theorem block_square (A : Matrix ι ι R) (hs : A.IsSymm) (f g : ι → R)
    (h : ∀ i, f i * g i = 0) :
    trace ((A + diagonal f + diagonal g) ^ 4) -
      trace ((A + diagonal f) ^ 4) - trace ((A + diagonal g) ^ 4) + trace (A ^ 4) =
      4 * ∑ i, ∑ j, f i * g j * (A i j) ^ 2 := by
  rw [block_product A f g h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.apply i j]
  ring

/-- A single shift reads a diagonal entry through the second moment. -/
theorem diagonal_shift (A : Matrix ι ι R) (i : ι) :
    trace ((A + single i i 1) ^ 2) - trace (A ^ 2) = 2 * A i i + 1 := by
  simp only [sq, add_mul, mul_add, trace_add]
  rw [trace_mul_comm A (single i i (1 : R)), trace_single_mul, one_smul,
    single_mul_single_same, one_mul, trace_single_eq_same]
  ring

/-- Unit-strength labelled probes determine a symmetric matrix with
nonnegative off-diagonal entries. No sign restriction is needed on the diagonal. -/
theorem recover [LinearOrder R] [IsStrictOrderedRing R] {A B : Matrix ι ι R}
    (sa : A.IsSymm) (sb : B.IsSymm)
    (na : ∀ i j, i ≠ j → 0 ≤ A i j) (nb : ∀ i j, i ≠ j → 0 ≤ B i j)
    (h₂ : trace (A ^ 2) = trace (B ^ 2))
    (h₄ : trace (A ^ 4) = trace (B ^ 4))
    (s₂ : ∀ i, trace ((A + single i i 1) ^ 2) = trace ((B + single i i 1) ^ 2))
    (s₄ : ∀ i, trace ((A + single i i 1) ^ 4) = trace ((B + single i i 1) ^ 4))
    (d₄ : ∀ i j, i ≠ j →
      trace ((A + single i i 1 + single j j 1) ^ 4) =
      trace ((B + single i i 1 + single j j 1) ^ 4)) :
    A = B := by
  ext i j
  by_cases h : i = j
  · subst j
    have hd := diagonal_shift A i
    rw [s₂ i, h₂, diagonal_shift B i] at hd
    exact mul_left_cancel₀ (OfNat.ofNat_ne_zero 2) (add_right_cancel hd.symm)
  have he := pair_square A sa h 1 1
  rw [d₄ i j h, s₄ i, s₄ j, h₄, pair_square B sb h 1 1, mul_one, mul_one] at he
  exact (sq_eq_sq₀ (na i j h) (nb i j h)).mp (mul_left_cancel₀ (OfNat.ofNat_ne_zero 4) he.symm)

end H1Methods.InverseSpectral.Trace
