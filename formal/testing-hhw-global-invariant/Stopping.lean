import Product
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d : ℕ} {U D : Items n} {ps : List (Items n)}

def stopping (D : Items n) (ps : List (Items n)) :=
  ∀ p ∈ ps, Disjoint D p ∨ 2 ≤ (D ∩ p).card

def outside (U D : Items n) (d : ℕ) (ps : List (Items n)) :=
  family (U \ D) (d - (D.card-1)) (ps.filter fun p => decide (Disjoint D p))

/-- A stopping set survives any one erasure. Any proper commitment can
therefore be extended to the same interior for every exterior solution. -/
theorem stopping_common (du : D ⊆ U) (pos : 0 < D.card) (sz : D.card - 1 ≤ d)
    (st : stopping D ps) :
    Common (family U d ps) D (outside U D d ps) (D.card-1) := by
  constructor
  · intro y hy
    exact (subset_sdiff.mp ((family_iff ..).mp hy).1).2
  intro T td small
  have miss : ¬ D ⊆ T := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨i,id,it⟩ := not_subset.mp miss
  refine ⟨D.erase i,erase_subset ..,fun h => notMem_erase i D (h id),
    fun a ha => mem_erase.mpr ⟨fun e => it (e ▸ ha),td ha⟩,?_⟩
  intro y hy
  obtain ⟨sub,yd,yhit⟩ := (family_iff ..).mp hy
  obtain ⟨yu,off⟩ := subset_sdiff.mp sub
  refine (family_iff ..).mpr ⟨union_subset ((erase_subset ..).trans du) yu,?_,?_⟩
  · rw [card_union_of_disjoint (Disjoint.mono_left (erase_subset ..) off.symm),
      card_erase_of_mem id,yd]
    omega
  intro p pp blank
  rcases st p pp with h|h
  · exact yhit p (List.mem_filter.mpr ⟨pp,decide_eq_true h⟩)
      (Disjoint.mono_left subset_union_right blank)
  · have few : D ∩ p ⊆ {i} := by
      intro a ha
      obtain ⟨ad,ap⟩ := mem_inter.mp ha
      apply mem_singleton.mpr
      by_contra ne
      exact disjoint_left.mp blank (mem_union_left y (mem_erase.mpr ⟨ne,ad⟩)) ap
    have le := card_le_card few
    rw [card_singleton] at le
    omega

theorem stop_extract (du : D ⊆ U) (pos : 0 < D.card) (sz : D.card - 1 ≤ d)
    (st : stopping D ps) (ny : (outside U D d ps).Nonempty)
    (s : Strategy n) (ok : solves s (family U d ps)) :
    ∃ t : Strategy n, solves t (outside U D d ps) ∧ D.card - 1 + t.height ≤ s.height :=
  common_extract s ok ny (stopping_common du pos sz st)

end GroupCutoff.Strategy.Global
