import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact two-drive consistency for one real offset and a single relaxation pole.
The observed numbers are u + i v at frequency 1 and w + i k z at frequency k.
Multiplication by each complex denominator gives the four real equations below.
No assertion is made about experimental calibration or the correct physical model. -/

namespace TwoDrive

def Fits (k u v w z a b x : ℝ) : Prop :=
  v = -x * (u-b) ∧ z = -x * (w-b) ∧
  a = u-b-x*v ∧ a = w-b-k^2*x*z

theorem differences {k u v w z a b x : ℝ} (h : Fits k u v w z a b x) :
    z-v = x*(u-w) ∧ u-w = x*(v-k^2*z) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  constructor
  · rw [h₁, h₂]; ring
  · linarith only [h₃,h₄]

theorem residual {k u v w z a b x : ℝ} (h : Fits k u v w z a b x) :
    (u-w)^2 = (z-v)*(v-k^2*z) := by
  obtain ⟨h₁,h₂⟩ := differences h
  rw [h₁, mul_comm x (u-w), mul_assoc, ← h₂, pow_two]

theorem recover {k u v w z a b x : ℝ} (h : Fits k u v w z a b x)
    (du : u ≠ w) (dv : v ≠ z) :
    x = (z-v)/(u-w) ∧ b = (v*w-z*u)/(v-z) ∧ a = u-b-x*v := by
  refine ⟨(eq_div_iff (sub_ne_zero.mpr du)).mpr (differences h).1.symm, ?_, h.2.2.1⟩
  apply (eq_div_iff (sub_ne_zero.mpr dv)).mpr
  rw [h.1,h.2.1]; ring

theorem construct {k u v w z x : ℝ} (hx : x ≠ 0)
    (du : u ≠ w) (ratio : x = (z-v)/(u-w))
    (eqn : (u-w)^2 = (z-v)*(v-k^2*z)) :
    ∃ a b, Fits k u v w z a b x := by
  have hz : z-v = x*(u-w) := ((eq_div_iff (sub_ne_zero.mpr du)).mp ratio).symm
  have hw : u-w = x*(v-k^2*z) := by
    rw [hz, mul_comm x (u-w), mul_assoc, pow_two] at eqn
    exact mul_left_cancel₀ (sub_ne_zero.mpr du) eqn
  have hv : x*(v/x) = v := by field_simp
  refine ⟨u-(u+v/x)-x*v, u+v/x, ?_, ?_, rfl, ?_⟩
  · linarith only [hv]
  · linarith only [hv,hz]
  · linarith only [hw]

theorem consistent (k u v w z : ℝ) (du : u ≠ w) (dv : v ≠ z) :
    (∃ a b x, 0 < x ∧ Fits k u v w z a b x) ↔
      0 < (z-v)/(u-w) ∧ (u-w)^2 = (z-v)*(v-k^2*z) := by
  constructor
  · rintro ⟨a,b,x,hx,h⟩
    exact ⟨(recover h du dv).1 ▸ hx, residual h⟩
  · rintro ⟨hx,hr⟩
    obtain ⟨a,b,h⟩ := construct (ne_of_gt hx) du rfl hr
    exact ⟨a,b,_,hx,h⟩

end TwoDrive

