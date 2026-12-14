import Capacity
open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {A U : Items n} {ps cs : Finset (Items n)}

/-- Discarding one representative per class still hits every non-rainbow row. -/
theorem hit_set (v : Classes U cs) :
    ∃ G : Items n, G.card ≤ decCost cs ∧
      ∀ p : Items n, (∃ D ∈ cs, 2 ≤ (D ∩ p).card) → ¬Disjoint G p := by
  induction cs using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert D cs fresh ih =>
    have sub : Classes U cs := ⟨fun _ m => v.live _ (mem_insert_of_mem m),
      fun _ m => v.inhabited _ (mem_insert_of_mem m),
      fun _ m _ k => v.apart _ (mem_insert_of_mem m) _ (mem_insert_of_mem k)⟩
    obtain ⟨G,size,hits⟩ := ih sub
    obtain ⟨x,xd⟩ := v.inhabited D (mem_insert_self ..)
    refine ⟨D.erase x ∪ G,?_,?_⟩
    · have eq : decCost (insert D cs) = D.card-1 + decCost cs := sum_insert fresh
      have := card_union_le (D.erase x) G
      rw [card_erase_of_mem xd] at this
      omega
    rintro p ⟨E,m,h⟩ bad
    obtain ⟨ne,miss⟩ := disjoint_union_left.mp bad
    rcases mem_insert.mp m with rfl|old
    · obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp h
      have uniq : ∀ i ∈ E ∩ p, i = x := by
        intro i mi
        by_contra diff
        exact disjoint_left.mp ne (mem_erase.mpr ⟨diff,(mem_inter.mp mi).1⟩) (mem_inter.mp mi).2
      exact ab ((uniq a ma).trans (uniq b mb).symm)
    exact hits p ⟨E,old,h⟩ miss

theorem packing_weak_dual (apart : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint p q)
    (meets : ∀ p ∈ ps, ¬Disjoint A p) : ps.card ≤ A.card := by
  induction ps using Finset.induction_on generalizing A with
  | empty => simp
  | @insert p ps fresh ih =>
    obtain ⟨x,xa,xp⟩ := not_disjoint_iff.mp (meets p (mem_insert_self ..))
    have rest : ∀ q ∈ ps, ¬Disjoint (A.erase x) q := by
      intro q mq
      obtain ⟨y,ya,yq⟩ := not_disjoint_iff.mp (meets q (mem_insert_of_mem mq))
      have ne : y ≠ x := by
        rintro rfl
        have diff : p ≠ q := by rintro rfl; contradiction
        exact disjoint_left.mp (apart p (mem_insert_self ..) q (mem_insert_of_mem mq) diff) xp yq
      exact not_disjoint_iff.mpr ⟨y,mem_erase.mpr ⟨ne,ya⟩,yq⟩
    have k := ih (fun _ m _ z => apart _ (mem_insert_of_mem m) _ (mem_insert_of_mem z)) rest
    rw [card_erase_of_mem xa] at k
    have := card_pos.mpr ⟨x,xa⟩
    rw [card_insert_of_notMem fresh]
    omega

theorem packing_cost (apart : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint p q)
    (val : Classes (U \ A) cs) (hit : paints cs (keepRows A ps.toList)) :
    ps.card ≤ A.card + decCost cs := by
  obtain ⟨G,size,good⟩ := hit_set val
  have covers : ∀ p ∈ ps, ¬Disjoint (A ∪ G) p := by
    intro p mp miss
    obtain ⟨ma,mg⟩ := disjoint_union_left.mp miss
    exact good p (hit p (List.mem_filter.mpr ⟨mem_toList.mpr mp,decide_eq_true ma⟩)) mg
  exact (packing_weak_dual apart covers).trans
    ((card_union_le A G).trans (Nat.add_le_add_left size _))

/-- During a scan of disjoint triples, the local mixed obstruction never
fires. The positive count includes the free triple. Each negative costs
three available sites. This says nothing about the final identification. -/
theorem scan_escapes {d a b t : ℕ}
    (apart : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint p q)
    (time : t+1 = ps.card+b) (sites : U.card + 3*b = 3*d+2)
    (val : Classes (U \ A) cs) (hit : paints cs (keepRows A ps.toList))
    (paid : A.card + decCost cs ≤ a) (small : a < d)
    (room : 3*(d-a)+2+a ≤ U.card) : t+2 ≤ 2*a+A.card := by
  have := packing_cost apart val hit
  omega

end GroupCutoff.Strategy.Global
