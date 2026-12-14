import H1Methods.Constraint
import H1Methods.Marking
import H1Methods.BitFilter

/-!
A new composition of three independently useful operators in the atlas.
Lifted samples are corrected by an idempotent E. Use it as the constant
coefficient of a filter and mark its degree before applying any readout Q.
No commutativity is required of the endomorphism coefficients.
-/
namespace H1Methods.Assembly

open Polynomial

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (L : V →ₗ[R] R) (b : V)

/-- The condition checked in the input space supplies precisely the ring
idempotent needed by the filter, even over a non-field. -/
theorem projection_square (hb : L b = 1) :
    Constraint.correct L b * Constraint.correct L b = Constraint.correct L b := by
  apply LinearMap.ext
  exact Constraint.idempotent hb

/-- Mark the filter degree. Every strictly positive degree below k vanishes.
At degree zero the order of composition is E after Q. -/
theorem marked_filter (hb : L b = 1) (Q : (Module.End R V)[X])
    {i k : ℕ} (hi : i < k) (j : ℕ) (v : V) :
    (((Marking.mark (BitFilter.gate (C (Constraint.correct L b) + X) k k) *
      Q.map C).coeff (i+j)).coeff i) v =
      if i = 0 then Constraint.correct L b (Q.coeff j v) else 0 := by
  rw [Marking.isolate, BitFilter.low_coeff (projection_square L b hb) hi]
  split
  · rfl
  · rw [zero_mul]
    rfl

/-- Simultaneously reconstruct a lifted root and remove low-order leakage
from an arbitrary polynomial readout. The j-th coefficient must act as the
identity, but there are no assumptions on the other coefficients. -/
theorem recover_marked {α ι : Type*} (lift : α → V) (P : α → R)
    (hb : L b = 1) (factor : ∀ x, L (lift x) = P x)
    (s : Finset ι) (w : ι → R) (sample : ι → α) (z : α)
    (root : P z = 0) (recover : ∑ x ∈ s, w x • lift (sample x) = lift z)
    (Q : (Module.End R V)[X]) {j : ℕ} (hQ : Q.coeff j = 1)
    {i k : ℕ} (hi : i < k) :
    (∑ x ∈ s, w x • (((Marking.mark (BitFilter.gate (C (Constraint.correct L b) + X) k k)
      * Q.map C).coeff (i+j)).coeff i) (lift (sample x))) =
      if i = 0 then lift z else 0 := by
  simp_rw [marked_filter L b hb Q hi j, hQ]
  by_cases h : i = 0
  · simp only [h, if_true]
    exact Constraint.interpolate lift P L b factor s w sample z root recover
  · simp [h]

/-- Replace the unit denominator by a chosen multiplier. For example take
a = L b rather than inverting it in an integral lattice. -/
theorem clear_denominator (v : V) :
    L (L b • v - L v • b) = 0 := by
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- The cleared correction preserves reconstruction up to a known scalar.
No division, regularity or invertibility of that scalar is required. -/
theorem cleared_interpolation {ι : Type*} (s : Finset ι) (w : ι → R)
    (samples : ι → V) (target : V) (hz : L target = 0)
    (h : ∑ i ∈ s, w i • samples i = target) :
    (∑ i ∈ s, w i • (L b • samples i - L (samples i) • b)) = L b • target := by
  let T : Module.End R V := L b • LinearMap.id - L.smulRight b
  have eq := congrArg T h
  rw [map_sum] at eq
  simp only [map_smul] at eq
  have ht : T target = L b • target := by
    change L b • target - L target • b = _
    rw [hz, zero_smul, sub_zero]
  exact eq.trans ht

end H1Methods.Assembly
