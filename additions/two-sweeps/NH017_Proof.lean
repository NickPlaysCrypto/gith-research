import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem two_ratios (s t B C x y : ℝ) (sep : s ≠ t)
    (a : x = B - s*C) (b : y = B - t*C) :
    C = (x-y)/(t-s) ∧ B = (t*x-s*y)/(t-s) := by
  have h : t-s ≠ 0 := sub_ne_zero.mpr (Ne.symm sep)
  rw [a, b]
  constructor <;> apply (eq_div_iff h).2 <;> ring

theorem one_ratio_kernel (s B C u : ℝ) : B+s*u-s*(C+u) = B-s*C := by
  ring

theorem affine_error_iff (x y z e : ℝ) :
    (∃ a b c : ℝ, a-2*b+c = 0 ∧ |x-a| ≤ e ∧ |y-b| ≤ e ∧ |z-c| ≤ e) ↔
    |x-2*y+z| ≤ 4*e := by
  constructor
  · rintro ⟨a, b, c, habc, ha, hb, hc⟩
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    rcases abs_le.mp hc with ⟨hc1, hc2⟩
    apply abs_le.mpr
    constructor <;> linarith
  · intro h
    rcases abs_le.mp h with ⟨h1, h2⟩
    refine ⟨x-(x-2*y+z)/4, y+(x-2*y+z)/4, z-(x-2*y+z)/4, ?_, ?_, ?_, ?_⟩
    · ring
    all_goals apply abs_le.mpr
    all_goals constructor <;> linarith

theorem quadratic_signature (s d B C H : ℝ) :
    (B-s*C+H*s^2) - 2*(B-(s+d)*C+H*(s+d)^2) +
    (B-(s+2*d)*C+H*(s+2*d)^2) = 2*H*d^2 := by
  ring

end PhysicsLab.NestedHorizons
