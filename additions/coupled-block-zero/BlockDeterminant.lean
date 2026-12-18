import Std

/-! Integer matrix controls for coupled versus diagonal blocks. -/
namespace BlockDeterminant

theorem gap_blocks (x m d : Int) :
    ((x+m)*(m-x)-d*d) * ((x-m)*(-m-x)-d*d) =
    (m*m-(x*x+d*d))^2 := by grind

theorem gap_missed_by_projection :
    ((3+5 : Int)*(5-3)-4*4 = 0) ∧ ((3-5 : Int)*(5-3) ≠ 0) := by decide

end BlockDeterminant
