import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem two_centers (H a b x y P Q R S : ℝ) (unit : x^2 + y^2 = 1)
    (hp : P = H - a/2 + b*(1-3*x^2/2))
    (hq : Q = H + a + b*(1-3*y^2/2))
    (hr : R = H + a + b) (hs : S = -3*b*x*y/2) :
    (P+Q+R)^2 - (P^2+Q^2+R^2+2*S^2) =
      6*H^2 + 6*H*(a+b) + 9/2*a*b*y^2 := by
  rw [hp,hq,hr,hs]
  linear_combination (-6*b*(H+a+b))*unit

theorem obstruction (a b x y P Q R S : ℝ) (unit : x^2 + y^2 = 1)
    (hp : P = 0 - a/2 + b*(1-3*x^2/2))
    (hq : Q = 0 + a + b*(1-3*y^2/2))
    (hr : R = 0 + a + b) (hs : S = -3*b*x*y/2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0) :
    (P+Q+R)^2 - (P^2+Q^2+R^2+2*S^2) ≠ 0 := by
  rw [two_centers 0 a b x y P Q R S unit hp hq hr hs]
  simp [ha,hb,hy]

theorem homogeneous_mixing (H a : ℝ) (hne : H ≠ 0) (ha : a ≠ 0) :
    ((H-a/2)+2*(H+a))^2 - ((H-a/2)^2+2*(H+a)^2) ≠ 6*H^2 := by
  intro he
  have h0 : H*a = 0 := by linarith
  exact (mul_ne_zero hne ha) h0

theorem clock_and_radial_test (A B k z r W D : ℝ)
    (clock : z = A-r^2*W) (radial : A*B*k = A*(4*W+r*D)-4*r^2*W^2)
    (hk : k ≠ 0) :
    (z+r^2*W)*(4*W+r*D)-4*r^2*W^2-k = 0 ↔ A*B = 1 := by
  have iden : (z+r^2*W)*(4*W+r*D)-4*r^2*W^2-k = (A*B-1)*k := by
    rw [clock]
    linear_combination -radial
  rw [iden, mul_eq_zero, sub_eq_zero, or_iff_left hk]

theorem expanded_lift (a da dda y v s V : ℝ) :
    (a*v+da*y)^2 + 2*(s-a*da*y*v-(da^2+a*dda)*y^2/2)-2*V =
      a^2*v^2+2*s-2*(V+a*dda*y^2/2) := by
  ring

end PhysicsLab.NestedHorizons
