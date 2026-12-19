import Std
set_option warningAsError true

theorem exclusion_424597 (c : Int) (lo : -322115 ≤ c) (hi : c ≤ 322115)
    (a : c ≤ -592921 + 430701 ∨ 719584 - 430701 ≤ c)
    (b : c ≤ -1576686 + 430701 ∨ 268483 - 430701 ≤ c)
    (d : c ≤ -225739 + 430701 ∨ 1107862 - 430701 ≤ c) : False := by omega

