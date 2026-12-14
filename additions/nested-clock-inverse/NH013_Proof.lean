import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PhysicsLab.NestedHorizons

theorem lapse_kernel (x y l : ℝ) (a : 0 < 1-2*x-l) (b : 0 < 1-2*y-l) :
    (x-l)/(1-2*x-l) - (y-l)/(1-2*y-l) =
    (x-y)*(1-3*l)/((1-2*x-l)*(1-2*y-l)) := by
  apply (eq_div_iff (ne_of_gt (mul_pos a b))).2
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt a),
      mul_comm (1-2*x-l) (1-2*y-l), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt b)]
  ring

theorem kernel_order (x y l : ℝ) (a : 0 < 1-2*x-l) (b : 0 < 1-2*y-l)
    (h : y < x) (s : 0 < 1-3*l) :
    0 < (x-l)/(1-2*x-l) - (y-l)/(1-2*y-l) := by
  rw [lapse_kernel x y l a b]
  exact div_pos (mul_pos (sub_pos.mpr h) s) (mul_pos a b)

theorem clock_inverse (x l c w z : ℝ) (hc : c ≠ 0)
    (hw : w = c*(x-l)) (hz : z = c*(1-3*x)) (hl : 1-3*l ≠ 0) :
    (w+l*z)/(z+3*w) = x := by
  rw [hw,hz]
  have d : c*(1-3*x)+3*(c*(x-l)) ≠ 0 := by
    rw [show c*(1-3*x)+3*(c*(x-l)) = c*(1-3*l) by ring]
    exact mul_ne_zero hc hl
  apply (div_eq_iff d).2
  ring

theorem vacuum_gap (c U e k : ℝ) (hc : c ≠ 0) :
    (c*e)^2/(c^2*U) - k = e^2/U - k := by
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem outgoing_boundary (v : ℝ) (hp : 0 ≤ v) (hv : v < 1) :
    (1-v)/(1-v^2) = 1/(1+v) := by
  have a : 1-v^2 ≠ 0 := by
    have d := mul_pos (sub_pos.mpr hv) (show 0 < 1+v by linarith)
    nlinarith
  have b : 1+v ≠ 0 := by linarith
  field_simp
  <;> ring

end PhysicsLab.NestedHorizons
