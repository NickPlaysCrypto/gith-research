import Std

namespace BandWindows

theorem odd_filling_obstruction (n ranks core : Nat)
    (h : 2 * n + 1 = 2 * ranks + 2 * core) : False := by omega

theorem paired_donor_balance (cr na si ox : Nat)
    (h : 6*cr + na + 4*si + ox = 5*cr + 2*na + 5*si + 2*ox) :
    cr = na + si + ox := by omega

theorem center_exclusion_InRh3PbS2 (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-735266) + 25001 ∨ (438094) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Sc2Al3Ru (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-446451) + 25001 ∨ (131905) - 25001 ≤ c)
    (p1 : c ≤ (10484) + 25001 ∨ (938305) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Ca2Mg3Si (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-521680) + 25001 ∨ (300410) - 25001 ≤ c)
    (p1 : c ≤ (158095) + 25001 ∨ (656943) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Hf4Al3 (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-1210588) + 25001 ∨ (1418924) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Zr4Al3 (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-1275453) + 25001 ∨ (1180718) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Mg2SiNi3 (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-876153) + 25001 ∨ (198804) - 25001 ≤ c)
    (p1 : c ≤ (73200) + 25001 ∨ (2855524) - 25001 ≤ c)
    : False := by omega

theorem center_exclusion_Mg2Ni3P (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (p0 : c ≤ (-456940) + 25001 ∨ (902942) - 25001 ≤ c)
    : False := by omega

end BandWindows
