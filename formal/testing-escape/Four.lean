import Three
open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {U B : Items n} {s : Strategy n}

theorem rows_to_three (n : ℕ) (j : ℕ) (pos : 0 < j) (small : j < 4) : row n j := by
  have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl
  · exact one_row n
  · exact two_row n
  · exact three_row n

theorem four_path (size : U.card = 14) (bu : B ⊆ U) (tr : B.card = 3)
    (sol : ∀ X ∈ family U 4 [B], s.result X = X) (short : s.height ≤ 10) :
    ∃ X ∈ family U 4 [B], ForcedPath 4 X s U ∅ {B} 0 3 ∧ 3 ≤ bigYes X s := by
  obtain ⟨X,m,p⟩ := triple_path size bu tr (by decide : 1 < 4) (rows_to_three n) sol (by omega)
  exact ⟨X,m,p,path_width p⟩

/-- On the positive side of a disjoint first test, the very next
question must hit a previous pool or spend at least three sites. -/
theorem second_disjoint {d h : ℕ} {P Q : Items n}
    (size : U.card = 3*d+2) (bu : B ⊆ U) (tr : B.card = 3)
    (pu : P ⊆ U) (big : 3 ≤ P.card) (off : Disjoint B P)
    (ad : 2 < d) (lower : row n (d-1)) (no : feasible (U \ Q) d h [P,B])
    (budget : h+4 ≤ 3*d) (avoid : Disjoint Q B) (pair : 2 ≤ (P \ Q).card) :
    3 ≤ (U ∩ Q).card := by
  by_contra! small
  obtain ⟨x,xm,y,ym,ne⟩ := one_lt_card.mp pair
  obtain ⟨xp,xq⟩ := mem_sdiff.mp xm
  obtain ⟨yp,yq⟩ := mem_sdiff.mp ym
  have xb := disjoint_right.mp off xp
  have rule : ∀ R ∈ [P,B], x ∈ R → y ∈ R := by
    intro R m t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact yp
    contradiction
  have u := mem_sdiff.mpr (show x ∈ U ∧ x ∉ Q from ⟨pu xp,xq⟩)
  have g := dominates u (mem_sdiff.mpr ⟨pu yp,yq⟩) (Ne.symm ne) (by omega) rule no
  rw [show keepRows {x} [P,B] = [B] by simp [keepRows,xp,xb]] at g
  have left : B ⊆ (U \ Q) \ {x} :=
    subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨bu,avoid.symm⟩,by simpa using xb⟩
  have := card_inter_add_card_sdiff U Q
  have l := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr u)
  rw [card_singleton] at l
  have := restart left tr.ge (by omega) (by omega) lower g
  omega

end GroupCutoff.Strategy.Global
