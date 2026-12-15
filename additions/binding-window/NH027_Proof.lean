import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem transverse_work (x y z u v w q : ℝ) :
    u*(q*(v*z-w*y)) + v*(q*(w*x-u*z)) + w*(q*(u*y-v*x)) = 0 := by
  ring

theorem radial_escape (A B C R t : ℝ) (ht : 0 < t)
    (late : |B| + |R-A| / t < C*t) : R < A + B*t + C*t^2 := by
  have h := (div_lt_iff₀ ht).mp (show |R-A| / t < C*t - |B| by linarith)
  have k := mul_le_mul_of_nonneg_right (neg_le_abs B) ht.le
  linarith [le_abs_self (R-A)]

theorem cone_tuning (j h L J : ℝ) (hj : 0 < j) (hh : 0 < h)
    (cone : J^2 = L^2 + (h*j)^2) :
    J^2 = L^2 + h^2*j ↔ j = 1 := by
  constructor
  · intro h1
    have eq : (h^2*j)*(j-1) = 0 := by linear_combination cone.symm - h1.symm
    have hz : h^2*j ≠ 0 := ne_of_gt (mul_pos (pow_pos hh 2) hj)
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hz)
  · intro hj1
    rw [cone, hj1]
    ring

theorem occupation_floor (d g p x : ℝ) (bloch : x^2 ≤ 4*p) :
    -g^2 ≤ d*(g*x+d*p) := by
  have a := mul_le_mul_of_nonneg_left bloch (sq_nonneg d)
  nlinarith only [a, sq_nonneg (2*g+d*x)]

theorem annulus_trap (r k a b U : ℝ) (hr : 0 < r) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b)
    (floorU : -k ≤ r*U) (energy : a+U*r^2 ≤ -b*r^2) :
    a/k < r ∧ r < k/b := by
  have hf := mul_le_mul_of_nonneg_right floorU hr.le
  have hsum : a + b*r^2 ≤ k*r := by linarith
  constructor
  · apply (div_lt_iff₀ hk).2
    linarith [mul_pos hb (pow_pos hr 2)]
  · apply (lt_div_iff₀ hb).2
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith

theorem tail_ratio (c f : ℝ) (hc : 0 < c) (hlt : c < 1)
    (force : (1+c)*f = 2*c^2) : 0 < f ∧ f < 1 := by
  have hp : 0 < 1+c := by linarith
  constructor
  · exact pos_of_mul_pos_right (by rw [force]; exact mul_pos (by norm_num) (pow_pos hc 2)) hp.le
  · apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith [mul_pos (show 0 < 1-c by linarith) (show 0 < 2*c+1 by linarith)]

theorem exact_tail_cost (r k g d : ℝ) (hk : 0 < k) (hr : 0 < r)
    (characteristic : (-k/r)^2 - d*(-k/r) - g^2 = 0) :
    d = g^2*r/k - k/r := by
  have h1 : k ≠ 0 := ne_of_gt hk
  have h2 : r ≠ 0 := ne_of_gt hr
  field_simp at characteristic ⊢
  linarith

theorem mode_threshold (o w c : ℝ) :
    (3*o-o)*(w-o) - c*(1+c)*o*w = o*((2-c-c^2)*w-2*o) := by
  ring

theorem tracking_obstruction (d g speed : ℝ) (hd : 0 < d) (hg : 0 < g)
    (tracked : (4*g^2/d^3)*speed = 0) : speed = 0 := by
  have hp : 0 < 4*g^2/d^3 := div_pos (mul_pos (by norm_num) (pow_pos hg 2)) (pow_pos hd 3)
  exact (mul_eq_zero.mp tracked).resolve_left (ne_of_gt hp)

end PhysicsLab.NestedHorizons
