import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem vieta_modes (a b o w c : ℝ) (ne : a ≠ b)
    (low : (3*o-a)*(w-a) = c*(1+c)*o*w)
    (high : (3*o-b)*(w-b) = c*(1+c)*o*w) :
    a+b = 3*o+w ∧ a*b = (3-c-c^2)*o*w := by
  have h : (a-b)*(a+b-(3*o+w)) = 0 := by linear_combination low - high
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))
  exact ⟨hs, by linear_combination -low + a*hs⟩

theorem mode_label_unique (a b o w v c d : ℝ) (ho : 0 < o) (hw : 0 < w)
    (hc : 0 < c) (hd : 0 < d)
    (sc : a+b = 3*o+w) (sd : a+b = 3*o+v)
    (pc : a*b = (3-c-c^2)*o*w) (pd : a*b = (3-d-d^2)*o*v) :
    w = v ∧ c = d := by
  have eq : w = v := by linarith
  subst v
  have h : (c-d)*((1+c+d)*o*w) = 0 := by linear_combination pc - pd
  have hn : (1+c+d)*o*w ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by linarith) ho) hw)
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)⟩

theorem mode_side (a b o w c : ℝ) (ho : 0 < o) (hb : o < b)
    (sum : a+b = 3*o+w) (prod : a*b = (3-c-c^2)*o*w) :
    a < o ↔ (2-c-c^2)*w < 2*o := by
  have id : (o-a)*(b-o) = (2*o-(2-c-c^2)*w)*o := by
    linear_combination o*sum - prod
  have iffpos : 0 < (o-a)*(b-o) ↔ 0 < (2*o-(2-c-c^2)*w)*o := by rw [id]
  simpa only [mul_pos_iff_of_pos_right (sub_pos.mpr hb), mul_pos_iff_of_pos_right ho,
    sub_pos] using iffpos

theorem affine_gap_test (x y z a b c u v : ℝ)
    (hx : a = u*x+v) (hy : b = u*y+v) (hz : c = u*z+v) :
    (z-y)*a + (x-z)*b + (y-x)*c = 0 := by
  rw [hx, hy, hz]
  ring

theorem affine_gap_error (x y z a b c A B C ea eb ec : ℝ) (hxy : x ≤ y) (hyz : y ≤ z)
    (ha : |a-A| ≤ ea) (hb : |b-B| ≤ eb) (hc : |c-C| ≤ ec)
    (law : (z-y)*A + (x-z)*B + (y-x)*C = 0) :
    |(z-y)*a + (x-z)*b + (y-x)*c| ≤ (z-y)*ea + (z-x)*eb + (y-x)*ec := by
  have h : (z-y)*a + (x-z)*b + (y-x)*c =
      (z-y)*(a-A) - (z-x)*(b-B) + (y-x)*(c-C) := by linear_combination law
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyz),
        abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz))]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hyz))
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hxy.trans hyz)))
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hxy)

end PhysicsLab.NestedHorizons
