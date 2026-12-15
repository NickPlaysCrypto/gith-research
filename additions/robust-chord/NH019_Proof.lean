import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem trend_with_drift (a b u v L : ℝ) (ordered : a ≤ b) (rate : u-v ≤ L) :
    a+u ≤ b+v+L := by
  linarith

theorem turn_forced (a b c d : ℝ) (up : a < b) (down : c < b) (again : c < d) :
    ¬ ((a ≤ b ∧ b ≤ c ∧ c ≤ d) ∨ (a ≤ b ∧ b ≤ c ∧ d ≤ c) ∨
       (a ≤ b ∧ c ≤ b ∧ d ≤ c) ∨ (b ≤ a ∧ c ≤ b ∧ d ≤ c) ∨
       (b ≤ a ∧ c ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ b ≤ c ∧ c ≤ d)) := by
  rintro (h | h | h | h | h | h)
  · exact (not_le.mpr down) h.2.1
  · exact (not_le.mpr down) h.2.1
  · exact (not_le.mpr again) h.2.2
  · exact (not_le.mpr up) h.1
  · exact (not_le.mpr up) h.1
  · exact (not_le.mpr up) h.1

theorem chord_defect (l x r a b H : ℝ) :
    (r-x)*(a+b*l+H*l^2) + (x-l)*(a+b*r+H*r^2)
    - (r-l)*(a+b*x+H*x^2) = (r-l)*H*(x-l)*(r-x) := by
  ring

theorem uniform_obstruction (l x r a b H e : ℝ) (hl : l ≤ x) (hr : x ≤ r) (sep : l < r)
    (lo : a+b*l+H*l^2 ≤ e) (hi : a+b*r+H*r^2 ≤ e)
    (mid : -e ≤ a+b*x+H*x^2) : H*(x-l)*(r-x) ≤ 2*e := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr sep)
  have s := chord_defect l x r a b H
  have h1 := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hr)
  have h2 := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hl)
  have h3 := mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr (le_of_lt sep))
  linarith only [s, h1, h2, h3]

theorem shifted_chord (x l r w : ℝ) (nonneg : 0 ≤ (x-l)*(r-x))
    (le : (x-l)*(r-x) ≤ w) :
    |x^2-((l+r)*x-l*r-w/2)| ≤ w/2 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem gap_ceiling (u v s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ s) :
    4*u*v ≤ s^2 := by
  have h1 : 0 ≤ s + (u+v) := by linarith
  nlinarith [sq_nonneg (u-v), mul_nonneg (sub_nonneg.mpr h) h1]

end PhysicsLab.NestedHorizons
