import Templates
open Finset
namespace GroupCutoff.Strategy.Global
variable {m n q : ℕ} {F Y : Finset (Items n)} {D : Items n}
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem triangle_0 : let P : Finset (Items 3) := ∅
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_1 : let P : Finset (Items 3) := {{0,1}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_2 : let P : Finset (Items 3) := {{1,2}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_3 : let P : Finset (Items 3) := {{0,1},{1,2}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_4 : let P : Finset (Items 3) := {{2,0}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_5 : let P : Finset (Items 3) := {{0,1},{2,0}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_6 : let P : Finset (Items 3) := {{1,2},{2,0}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel
theorem triangle_7 : let P : Finset (Items 3) := {{0,1},{1,2},{2,0}}
    ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by decide +kernel

theorem triangle_table : ∀ P ∈ triRows.powerset, ∀ j ∈ range 4, tight (atSize P j) 2 (if j = 2 then 1 else 0) := by
  have form : ∀ P ∈ triRows.powerset,
    P = ∅ ∨
    P = {{0,1}} ∨
    P = {{1,2}} ∨
    P = {{0,1},{1,2}} ∨
    P = {{2,0}} ∨
    P = {{0,1},{2,0}} ∨
    P = {{1,2},{2,0}} ∨
    P = {{0,1},{1,2},{2,0}} := by decide +kernel
  intro P hp
  rcases form P hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triangle_0
  · exact triangle_1
  · exact triangle_2
  · exact triangle_3
  · exact triangle_4
  · exact triangle_5
  · exact triangle_6
  · exact triangle_7


end GroupCutoff.Strategy.Global
