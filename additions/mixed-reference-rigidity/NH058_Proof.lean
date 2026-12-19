import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem shell_clock_alignment (x t : ℝ) (hx : 0 < x) :
    x * Real.exp x * Real.exp (-(t + (1 + x + Real.log x))) =
      Real.exp (-1 - t) := by
  calc
    _ = Real.exp (Real.log x) * Real.exp x * Real.exp (-(t + (1 + x + Real.log x))) := by
      rw [Real.exp_log hx]
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem outgoing_dilation_invariance (a x y r s : ℝ) (ha : 0 < a) (h : x ≠ y) :
    (a*r)*(a*s)/(a*x-a*y)^2 = r*s/(x-y)^2 := by
  rw [← mul_sub]
  have ne := sub_ne_zero.mpr h
  have hn := ha.ne'
  field_simp <;> ring

theorem shell_mixed_order (a b z v d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (hv : 0 < v) (hd : 0 < d) :
    a*d/(v+a*z)^2 < b*d/(v+b*z)^2 ↔ 0 < (b-a)*(v^2-a*b*z^2) := by
  have ap : 0 < v+a*z := add_pos hv (mul_pos ha hz)
  have bp : 0 < v+b*z := add_pos hv (mul_pos hb hz)
  rw [div_lt_div_iff₀ (pow_pos ap 2) (pow_pos bp 2), ← sub_pos]
  have factor : b*d*(v+a*z)^2-a*d*(v+b*z)^2 =
      d*((b-a)*(v^2-a*b*z^2)) := by ring
  rw [factor, mul_pos_iff_of_pos_left hd]

theorem shell_mixed_rigidity (x y a b u v : ℝ)
    (ha : 0 < a) (hx : x < u) (hy : y < u) (huv : u < v)
    (first : a/(u-x)^2 = b/(u-y)^2) (second : a/(v-x)^2 = b/(v-y)^2) :
    x = y ∧ a = b := by
  have hux := sub_pos.mpr hx
  have huy := sub_pos.mpr hy
  have hvx := sub_pos.mpr (hx.trans huv)
  have hvy := sub_pos.mpr (hy.trans huv)
  have e := (div_eq_div_iff (pow_ne_zero 2 hux.ne') (pow_ne_zero 2 huy.ne')).mp first
  have f := (div_eq_div_iff (pow_ne_zero 2 hvx.ne') (pow_ne_zero 2 hvy.ne')).mp second
  have g : ((u-y)*(v-x))^2 = ((v-y)*(u-x))^2 := by
    apply mul_left_cancel₀ ha.ne'
    rw [mul_pow, mul_pow, ← mul_assoc, e, ← mul_assoc a, f]
    ring
  have h : (u-y)*(v-x) = (v-y)*(u-x) := by
    have pos := add_pos (mul_pos huy hvx) (mul_pos hvy hux)
    apply mul_left_cancel₀ pos.ne'
    linarith
  have same : x = y := by
    apply mul_left_cancel₀ (sub_pos.mpr huv).ne'
    linarith
  subst y
  exact ⟨rfl, mul_right_cancel₀ (pow_ne_zero 2 hux.ne') e⟩

end PhysicsLab.NestedHorizons
