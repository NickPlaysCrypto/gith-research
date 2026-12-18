import Std

/-! Integer consequences of two supplied gaps. Units are microelectronvolts.
The electronic calculation and the derivation of the gaps are assumptions. -/
namespace BandShift

theorem center_exclusion_76345 (c r : Int)
    (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (a : c ≤ -803517 + r ∨ 480027 - r ≤ c)
    (b : c ≤ -478081 + r ∨ 905543 - r ≤ c) :
    479054 ≤ r := by omega

theorem width_or_shift_76345 (c e : Int)
    (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (a : c ≤ -803517 + (25001+e) ∨ 480027 - (25001+e) ≤ c)
    (b : c ≤ -478081 + (25001+e) ∨ 905543 - (25001+e) ≤ c) :
    454053 ≤ e := by omega

end BandShift
