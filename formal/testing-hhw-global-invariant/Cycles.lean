import Triangle
import SquareA
import SquareB
open Finset
namespace GroupCutoff.Strategy.Global
variable {m n q : ℕ} {F Y : Finset (Items n)} {D : Items n}
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem split_rows {α : Type} [DecidableEq α] (a : α) (S : Finset α)
    (f : Finset α → Prop) (skip : ∀ P ∈ S.powerset, f P)
    (take : ∀ P ∈ S.powerset, f (insert a P)) :
    ∀ P ∈ (insert a S).powerset, f P := by
  intro P hp
  rw [powerset_insert] at hp
  rcases mem_union.mp hp with h|h
  · exact skip P h
  · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    exact take T ht

theorem square_table : ∀ P ∈ squareRows.powerset, ∀ j ∈ range 5,
    tight (atSize P j) 1 (squareValue P j) := by
  unfold squareRows
  rw [← insert_empty_eq ({3,0} : Items 4)]
  apply split_rows
  · apply split_rows
    · apply split_rows
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_0
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_8
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_4
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_12
    · apply split_rows
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_2
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_10
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_6
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_14
  · apply split_rows
    · apply split_rows
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_1
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_9
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_5
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_13
    · apply split_rows
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_3
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_11
      · apply split_rows
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_7
        · intro P hp
          have eq : P = ∅ := by simpa using hp
          subst P
          exact square_15

end GroupCutoff.Strategy.Global
