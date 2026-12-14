import Templates
open Finset
namespace GroupCutoff.Strategy.Global
variable {m n q : ℕ} {F Y : Finset (Items n)} {D : Items n}
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem square_0 : let P : Finset (Items 4) := ∅
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_1 : let P : Finset (Items 4) := {{0,1}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_2 : let P : Finset (Items 4) := {{1,2}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_3 : let P : Finset (Items 4) := {{0,1},{1,2}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_4 : let P : Finset (Items 4) := {{2,3}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_5 : let P : Finset (Items 4) := {{0,1},{2,3}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_6 : let P : Finset (Items 4) := {{1,2},{2,3}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_7 : let P : Finset (Items 4) := {{0,1},{1,2},{2,3}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel

end GroupCutoff.Strategy.Global
