import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.BigOperators

/-!
Lift a nonlinear constraint to a linear observation, then correct every sample.
The correction may leave the image of the lift. Only linear data are recovered.
-/

namespace H1Methods.Constraint

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Remove the residual measured by L in the direction b. -/
def correct (L : V →ₗ[R] R) (b : V) : V →ₗ[R] V :=
  LinearMap.id - L.smulRight b

theorem correct_apply (L : V →ₗ[R] R) (b v : V) :
    correct L b v = v - L v • b := rfl

theorem residual (L : V →ₗ[R] R) (b v : V) :
    L (correct L b v) = L v * (1 - L b) := by
  rw [correct_apply, map_sub, map_smul, smul_eq_mul, mul_sub, mul_one]

theorem vanishes {L : V →ₗ[R] R} {b : V} (hb : L b = 1) (v : V) :
    L (correct L b v) = 0 := by
  rw [residual, hb, sub_self, mul_zero]

theorem fixed_iff {L : V →ₗ[R] R} {b : V} (hb : L b = 1) (v : V) :
    correct L b v = v ↔ L v = 0 := by
  constructor
  · intro h
    exact h ▸ vanishes hb v
  · intro h
    rw [correct_apply, h, zero_smul, sub_zero]

theorem idempotent {L : V →ₗ[R] R} {b : V} (hb : L b = 1) (v : V) :
    correct L b (correct L b v) = correct L b v :=
  (fixed_iff hb _).2 (vanishes hb v)

/-- If a scalar divides the residual, correction leaves the vector unchanged
modulo that scalar times the module. In particular one can use a prime power. -/
theorem preserves_congruence (L : V →ₗ[R] R) (b v : V) {a : R} (h : a ∣ L v) :
    ∃ w : V, v - correct L b v = a • w := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t • b, by rw [correct_apply, sub_sub_cancel, ht, mul_smul]⟩

/-- A coordinate change may move the correction direction, provided it transports
both the direction and the equation. Invertibility is unnecessary. -/
theorem transport (L : V →ₗ[R] R) (L' : W →ₗ[R] R) (T : V →ₗ[R] W)
    (h : ∀ v, L' (T v) = L v) (b v : V) :
    T (correct L b v) = correct L' (T b) (T v) := by
  rw [correct_apply, correct_apply, map_sub, map_smul, h]

/-- Any linear combination recovering a lifted root still recovers it after
termwise correction. The individual samples need not be roots. -/
theorem interpolate {α ι : Type*} (lift : α → V) (P : α → R)
    (L : V →ₗ[R] R) (b : V) (factor : ∀ x, L (lift x) = P x)
    (s : Finset ι) (w : ι → R) (sample : ι → α) (z : α)
    (root : P z = 0) (recover : ∑ i ∈ s, w i • lift (sample i) = lift z) :
    ∑ i ∈ s, w i • correct L b (lift (sample i)) = lift z := by
  have h := congrArg (correct L b) recover
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (by rw [correct_apply, factor, root, zero_smul, sub_zero])

end H1Methods.Constraint
