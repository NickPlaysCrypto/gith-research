import Std

namespace Transverse

theorem common_scalar (u v x y : Int) :
    (u*x)*(v*y) - (u*y)*(v*x) = 0 := by grind

theorem two_channels (u v x y p q : Int) :
    (u*x+p)*(v*y+q) - (u*y+q)*(v*x+p) =
    (u-v)*(x*q-y*p) := by grind

theorem common_reference (a b c d r : Int) :
    (a*r+b*r+c*r+d*r)^2 = (a^2+b^2+c^2+d^2)*r^2 +
    2*(a*b+a*c+a*d+b*c+b*d+c*d)*r^2 := by grind

theorem matched_cubic_ambiguity (a b z : Int) :
    ((a+z)+(b-z) = a+b) ∧ (-((a+z)+(b-z)) = -(a+b)) ∧
    (5*(a+z)+6*(b-z) = 5*a+6*b-z) := by omega

theorem fifth_order_recovery (a b p q e h : Int)
    (s : -(e) ≤ (a+b)-(p+q) ∧ (a+b)-(p+q) ≤ e)
    (t : -(h) ≤ (5*a+6*b)-(5*p+6*q) ∧ (5*a+6*b)-(5*p+6*q) ≤ h) :
    (-(6*e+h) ≤ a-p ∧ a-p ≤ 6*e+h) ∧
    (-(5*e+h) ≤ b-q ∧ b-q ≤ 5*e+h) := by omega

end Transverse
