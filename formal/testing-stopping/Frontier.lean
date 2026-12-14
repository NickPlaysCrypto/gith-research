import Singleton
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d a t h : ℕ} {U D P : Items n} {ps : List (Items n)} {y : Fin n}

/-- The one smaller unrestricted row needed in an inductive application. -/
def row (n j : ℕ) :=
  ∀ V : Items n, V.card = 3*j+2 → ∀ h, feasible V j h [] → 3*j ≤ h

theorem extend_row (lower : row n d) (large : 3*d+2 ≤ U.card) (ok : feasible U d h []) :
    3*d ≤ h := by
  obtain ⟨V,vu,vc⟩ := exists_subset_card_eq large
  obtain ⟨s,lo,sol⟩ := ok
  refine lower V vc h ⟨s,lo,?_⟩
  intro X m
  obtain ⟨xv,xd,hits⟩ := (family_iff ..).mp m
  exact sol X ((family_iff ..).mpr ⟨xv.trans vu,xd,hits⟩)

/-- If a paid prefix makes every row hit two of a+1 sites, the saved
pivots leave one site live for the lower row. -/
theorem prefix_cost (du : D ⊆ U) (size : D.card = a+1)
    (cover : ∀ p ∈ ps, 2 ≤ (D ∩ p).card)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (can : feasible U d h ps) :
    3*(d-a)+a ≤ h := by
  obtain ⟨i,id⟩ := card_pos.mp (show 0 < D.card by omega)
  have z := stop_retain du id (show D.card - 1 ≤ d by omega)
    (fun p m => Or.inr (cover p m)) can
  have no : keepRows D ps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨pp,off⟩ := List.mem_filter.mp hp
    have g := cover p pp
    rw [disjoint_iff_inter_eq_empty.mp (of_decide_eq_true off),card_empty] at g
    omega
  rw [no,show D.card - 1 = a by omega] at z
  have r : 3*(d-a)+2 ≤ (U \ D.erase i).card := by
    rw [card_sdiff_of_subset ((erase_subset ..).trans du),card_erase_of_mem id]; omega
  have := extend_row lower r z
  omega

/-- In a putative short positive-triple tree, no such prefix can have
already spent 2a-1 ordinary questions. Free B is included among the rows. -/
theorem prefix_obstruction (du : D ⊆ U) (size : D.card = a+1)
    (cover : ∀ p ∈ ps, 2 ≤ (D ∩ p).card)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (can : feasible U d h ps) (budget : t+h+2 ≤ 3*d) :
    t + 2 ≤ 2*a := by
  have := prefix_cost du size cover ad room lower can
  omega

/-- Base row for one mark. -/
theorem one_row (n : ℕ) : row n 1 := by
  intro V size h can
  have le := capacity_history can
  rw [family,card_powersetCard,size] at le
  by_contra! small
  have := le.trans (Nat.pow_le_pow_right (by decide) (show h ≤ 2 by omega))
  exact (by decide : ¬ (3*1+2).choose 1 ≤ 2^2) this

/-- An unconditional instance for every d >= 2, with d sites doubly
hitting all the rows and at least d+4 live sites. -/
theorem final_row_obstruction (du : D ⊆ U) (size : D.card = d)
    (cover : ∀ p ∈ ps, 2 ≤ (D ∩ p).card) (ad : 2 ≤ d)
    (room : d+4 ≤ U.card) (can : feasible U d h ps) (budget : t+h+2 ≤ 3*d) :
    t+4 ≤ 2*d := by
  have lo : row n (d-(d-1)) := by rw [show d-(d-1)=1 by omega]; exact one_row n
  have := prefix_obstruction du (a := d-1) (by omega) cover (by omega)
    (by omega) lo can budget
  omega

end GroupCutoff.Strategy.Global
