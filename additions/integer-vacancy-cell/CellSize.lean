import Std

/-! Exact stoichiometric and squared-distance checks, after scaling to integers. -/
namespace CellSize

theorem defect_cell_mismatch (n g t : Nat)
    (ga : 100*g=32*n) (ge : 100*t=139*n) (pos : 0<n) :
    100 ≤ n := by omega

theorem minimum_example :
    100 * 32 = (32:Nat) * 100 ∧ 100 * 139 = (139:Nat) * 100 ∧
    32 + 139 + 29 = (2:Nat)*100 := by decide

theorem contact_order (a c : Int) :
    3*a^2 + c^2 < 9*a^2 ↔ c^2 < 6*a^2 := by omega

end CellSize
