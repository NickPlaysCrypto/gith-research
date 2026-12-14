import Templates
open Finset
namespace GroupCutoff.Strategy.Global
variable {m n q : ℕ} {F Y : Finset (Items n)} {D : Items n}
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem square_8 : let P : Finset (Items 4) := {{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_9 : let P : Finset (Items 4) := {{0,1},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_10 : let P : Finset (Items 4) := {{1,2},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_11 : let P : Finset (Items 4) := {{0,1},{1,2},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_12 : let P : Finset (Items 4) := {{2,3},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_13 : let P : Finset (Items 4) := {{0,1},{2,3},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_14 : let P : Finset (Items 4) := {{1,2},{2,3},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel
theorem square_15 : let P : Finset (Items 4) := {{0,1},{1,2},{2,3},{3,0}}
    ∀ j ∈ range 5, tight (atSize P j) 1 (squareValue P j) := by decide +kernel


end GroupCutoff.Strategy.Global
