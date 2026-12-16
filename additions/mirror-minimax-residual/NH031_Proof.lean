import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem trapping_sign (r m : ℝ) (hr : 0 < r) :
    ((r - 2*m)/r^2 < 0 ∧ -2/r < 0) ↔ r < 2*m := by
  rw [div_lt_iff₀ (pow_pos hr 2), div_lt_iff₀ hr, zero_mul, zero_mul]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith

theorem boost_product (x y z : ℝ) (hz : 0 < z) :
    (z*x)*(y/z) = x*y := by
  field_simp

theorem opposite_norm_sign (a b scale : ℝ) (ha : a < 0) (hb : 0 < b)
    (hs : 0 ≤ scale) : a ≠ scale*b := by
  exact ne_of_lt (lt_of_lt_of_le ha (mul_nonneg hs hb.le))

theorem different_slices (x y p q : ℝ) (h : 1 < x) (l : y < 1)
    (hp : (x-1)*Real.exp (p*(x-y)) = 1-y)
    (hq : (x-1)*Real.exp (q*(x-y)) = 1-y) : p = q := by
  have he := mul_left_cancel₀ (ne_of_gt (sub_pos.mpr h)) (hp.trans hq.symm)
  have he' := Real.exp_injective he
  exact mul_right_cancel₀ (ne_of_gt (sub_pos.mpr (l.trans h))) he'

theorem hermitian_flip_loss (s t h : ℝ) (norm : s^2 + t^2 = 1) :
    (s*h-t)^2 + (t*h-s)^2 = (h-2*s*t)^2 + (s^2-t^2)^2 := by
  linear_combination (h^2-s^2-t^2)*norm

theorem mirror_necessary (s t u v b e : ℝ) (hs : 0 < s) (hu : 0 < u)
    (one : |s*b-t| ≤ e) (two : |u*b-v| ≤ e) :
    |s*v-u*t| ≤ (s+u)*e := by
  have id : s*v-u*t = u*(s*b-t)-s*(u*b-v) := by ring
  rw [id,add_mul,add_comm (s*e)]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left one hu.le
  · rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left two hs.le

theorem mirror_attained (s t u v : ℝ) (hs : 0 < s) (hu : 0 < u) :
    let b := (t+v)/(s+u)
    s*b-t = (s*v-u*t)/(s+u) ∧
    u*b-v = -(s*v-u*t)/(s+u) := by
  have h := ne_of_gt (add_pos hs hu)
  dsimp
  constructor <;> field_simp <;> ring

theorem thermal_same_scale (k m n a b : ℝ) (hk : 0 < k) :
    Real.exp (-(k*(m*a))) = Real.exp (-(k*(n*b))) ↔ m*a = n*b := by
  constructor
  · intro h
    exact mul_left_cancel₀ (ne_of_gt hk) (neg_inj.mp (Real.exp_injective h))
  · intro h
    rw [h]

theorem entropy_compensation (a g theta rate : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hi : theta < 0) (stationary : a*theta + 4*g*rate = 0) :
    0 < rate := by
  have hp := mul_neg_of_pos_of_neg ha hi
  apply pos_of_mul_pos_right _ hg.le
  linarith

end PhysicsLab.NestedHorizons
