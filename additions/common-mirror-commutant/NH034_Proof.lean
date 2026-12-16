import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace PhysicsLab.NestedHorizons

theorem common_mirror_iff {S : Type*} [Monoid S] (A B C D U : S)
    (rightInv : C * D = 1) (base : A * C = C * B) :
    A * (U * C) = (U * C) * B ↔ A * U = U * A := by
  have shift : (U * C) * B = (U * A) * C := by
    rw [mul_assoc, ← base, mul_assoc U A C]
  rw [← mul_assoc A U C, shift]
  constructor
  · intro h
    have w := congrArg (fun x => x * D) h
    change (A * U) * C * D = (U * A) * C * D at w
    rwa [mul_assoc _ C D, mul_assoc _ C D, rightInv, mul_one, mul_one] at w
  · intro h
    rw [h]

theorem opposite_phase_floor (s t a b : ℝ) (norm : s^2 + t^2 = 1) :
    1 ≤ max ((s*a-t)^2+(t*b-s)^2) ((s*a+t)^2+(t*b+s)^2) := by
  have h : 2 ≤ ((s*a-t)^2+(t*b-s)^2) + ((s*a+t)^2+(t*b+s)^2) := by
    nlinarith [sq_nonneg (s*a), sq_nonneg (t*b)]
  rcases le_total ((s*a-t)^2+(t*b-s)^2) ((s*a+t)^2+(t*b+s)^2) with h' | h'
  · apply le_max_of_le_right
    linarith
  · apply le_max_of_le_left
    linarith

theorem loss_minimum_identity (s t b c d : ℝ) (norm : s^2+t^2 = 1)
    (split : c^2+d^2 = 1) :
    (s^2 + t^2*d^2)*((s*b-t*c)^2 + t^2*d^2*(1+b^2)) =
    ((s^2+t^2*d^2)*b-s*t*c)^2 + t^2*d^2 := by
  linear_combination t^2*d^2*norm + t^4*d^2*split

end PhysicsLab.NestedHorizons
