import Frontier

open Finset
namespace GroupCutoff.Strategy.Global
variable {n h : ℕ} {U : Items n}

theorem dilute_pair (ok : feasible U 2 (h+1) []) :
    ∃ V : Items n, V ⊆ U ∧ feasible V 2 h [] ∧
      V.card.choose 2 ≤ 2^h ∧ U.card.choose 2 ≤ 2^h + V.card.choose 2 := by
  obtain ⟨Q,no,yes⟩ := branch_history ok
  refine ⟨U \ Q,sdiff_subset,no,?_,?_⟩
  · simpa only [family, card_powersetCard] using capacity_history no
  · have e := capacity_history yes
    rw [count_hit,family,family,card_powersetCard,card_powersetCard] at e
    omega

theorem pair_six (size : U.card = 6) (ok : feasible U 2 4 []) : False := by
  obtain ⟨V,_,_,le,ge⟩ := dilute_pair (h := 3) ok
  rw [size,show (6:ℕ).choose 2 = 15 by decide] at ge
  by_cases u : V.card ≤ 4
  · have b := Nat.choose_le_choose 2 u
    rw [show (4:ℕ).choose 2 = 6 by decide] at b
    omega
  have b := Nat.choose_le_choose 2 (show 5 ≤ V.card by omega)
  rw [show (5:ℕ).choose 2 = 10 by decide] at b
  omega

theorem two_row (n : ℕ) : row n 2 := by
  intro V size h can
  by_contra! small
  obtain ⟨s,lo,ok⟩ := can
  obtain ⟨W,_,no,le,ge⟩ := dilute_pair (U := V) (h := 4) ⟨s,by omega,ok⟩
  rw [size,show (3*2+2:ℕ).choose 2 = 28 by decide] at ge
  have high : 6 ≤ W.card := by
    by_contra! b
    have t := Nat.choose_le_choose 2 (show W.card ≤ 5 by omega)
    rw [show (5:ℕ).choose 2 = 10 by decide] at t
    omega
  have low : W.card ≤ 6 := by
    by_contra! b
    have t := Nat.choose_le_choose 2 (show 7 ≤ W.card by omega)
    rw [show (7:ℕ).choose 2 = 21 by decide] at t
    omega
  exact pair_six (by omega) no

/-- An unconditional prefix exclusion for every d >= 3. -/
theorem penultimate_row (D : Items n) {ps : List (Items n)} {d t : ℕ}
    (du : D ⊆ U) (size : D.card = d-1)
    (cover : ∀ p ∈ ps, 2 ≤ (D ∩ p).card) (ad : 3 ≤ d)
    (room : d+6 ≤ U.card) (can : feasible U d h ps) (budget : t+h+2 ≤ 3*d) :
    t+6 ≤ 2*d := by
  have lo : row n (d-(d-2)) := by rw [show d-(d-2)=2 by omega]; exact two_row n
  have := prefix_obstruction du (a := d-2) (by omega) cover (by omega)
    (by omega) lo can budget
  omega

def triTests : List (Items 10) := [{0,1,2},{0,3,4},{1,3,5}]
def triBlock : Items 10 := {0,1,3}

theorem triangle_eight (s : Strategy 10)
    (ok : solves s (family univ 4 triTests)) : 8 ≤ s.height := by
  have hit : ∀ p ∈ triTests, 2 ≤ (triBlock ∩ p).card := by decide +kernel
  exact prefix_cost (D := triBlock) (U := univ) (a := 2) (d := 4)
    (subset_univ _) (by decide +kernel) hit (by decide) (by rw [card_fin])
    (two_row 10) ⟨s,le_rfl,ok⟩

end GroupCutoff.Strategy.Global
