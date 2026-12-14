import Forced
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d f e : ℕ} {U A B X : Items n} {ps : Finset (Items n)}
  {s : Strategy n}

/-- Counts on the real run, without reference to the adversary's state. -/
def bigYes (X : Items n) : Strategy n → ℕ
  | .leaf _ => 0
  | .test Q l r => if Disjoint X Q then bigYes X l
      else (if 3 ≤ Q.card then 1 else 0) + bigYes X r

theorem path_width (path : ForcedPath d X s U A ps e f) : f ≤ bigYes X s := by
  induction path with
  | stop => exact Nat.zero_le _
  | idle _ ans _ ih | retireOne _ _ _ ans _ ih =>
    rw [bigYes,if_neg ans]; omega
  | skip _ _ ans _ ih => rwa [bigYes,if_pos ans]
  | openPool _ large _ _ _ ans _ ih =>
    rw [bigYes,if_neg ans,if_pos (large.trans (card_le_card inter_subset_right))]
    omega

theorem width_obstruction (size : U.card = 3*d+2) (bu : B ⊆ U) (tr : B.card = 3)
    (ad : 1 < d) (rows : ∀ j, 0 < j → j < d → row n j)
    (sol : ∀ X ∈ family U d [B], s.result X = X)
    (cap : ∀ X ∈ family U d [B], bigYes X s < d-1) : 3*d-1 ≤ s.height := by
  by_contra! bad
  obtain ⟨X,m,path⟩ := triple_path size bu tr ad rows sol (by omega)
  exact (cap X m).not_ge (path_width path)

/-- The first pool must touch at least three available sites. -/
theorem first_large {Q : Items n} (size : U.card = 3*d+2) (bu : B ⊆ U)
    (tr : B.card = 3) (ad : 1 < d) (lower : row n (d-1))
    (no : feasible (U \ Q) d f [B]) (yes : feasible U d f [Q,B])
    (budget : f+3 ≤ 3*d) : 3 ≤ (U ∩ Q).card := by
  have wide : ∀ p ∈ [B], 3 ≤ (U ∩ p).card := by simp [inter_eq_right.mpr bu,tr]
  have := forced_size (a := 1) wide (by simp) ad (by omega) lower no yes (by omega)
  omega
end GroupCutoff.Strategy.Global
