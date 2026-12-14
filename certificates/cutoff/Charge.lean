import OnePool
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

def charge (h s : ℕ) := if 1 < s then h-1 else h

theorem fixed_member {U S : Items n} {d h : ℕ} {ps : List (Items n)}
    (f : feasible U d h ps) (su : S ⊆ U) (pos : 0 < S.card)
    (same : ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ ps, x ∈ p ↔ y ∈ p) :
    ∃ x ∈ S, ∃ t : Strategy n, t.height ≤ charge h S.card ∧
      ∀ A ∈ family U d ps, x ∈ A → t.result A = A := by
  obtain ⟨s,hs,ok⟩ := f
  unfold charge
  split
  · rename_i two
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    obtain ⟨t,ht,good⟩ := save s _ x y ne (history_twins d (su hx) (su hy) ne (same x hx y hy)) ok
    exact ⟨x,hx,t,by omega,good⟩
  · obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,hx,s,hs,fun A ha _ => ok A ha⟩

theorem fixed_two {U P Q : Items n} {d h : ℕ} (f : feasible U d h [Q,P])
    (hd : 0 < d) (pu : P ⊆ U) (pos : 0 < (P ∩ Q).card) :
    Can (d-1) (U.card-1) (U.card-1) (charge h (P ∩ Q).card) := by
  have s : P ∩ Q ⊆ U := inter_subset_left.trans pu
  obtain ⟨x,hx,t,ht,ok⟩ := fixed_member f s pos (by
    intro x a y b r hr
    obtain ⟨xp,xq⟩ := mem_inter.mp a
    obtain ⟨yp,yq⟩ := mem_inter.mp b
    simp at hr
    rcases hr with rfl|rfl <;> simp_all)
  apply full_pool
  apply restrict_yes t (s hx) hd ht
  intro A au ac ax
  apply ok A _ ax
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  have ap : ¬ Disjoint A P := fun z => disjoint_left.mp z ax xp
  have aq : ¬ Disjoint A Q := fun z => disjoint_left.mp z ax xq
  simp [family_iff,au,ac,ap,aq]

theorem fixed_one {U P Q : Items n} {d h : ℕ} (f : feasible U d h [Q,P])
    (hd : 0 < d) (pu : P ⊆ U) (qu : Q ⊆ U) (pos : 0 < (Q \ P).card) :
    Can (d-1) (U.card-1) P.card (charge h (Q \ P).card) := by
  have sub : Q \ P ⊆ U := sdiff_subset.trans qu
  obtain ⟨x,hx,t,ht,ok⟩ := fixed_member f sub pos (by
    intro x a y b r hr
    obtain ⟨xq,xp⟩ := mem_sdiff.mp a
    obtain ⟨yq,yp⟩ := mem_sdiff.mp b
    simp at hr
    rcases hr with rfl|rfl <;> simp_all)
  obtain ⟨xq,xp⟩ := mem_sdiff.mp hx
  have pe : P ⊆ U.erase x := by
    intro z zp
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,pu zp⟩
  refine ⟨n,U.erase x,P,pe,card_erase_of_mem (sub hx),rfl,fixOne x t,(fixOne_height ..).trans ht,?_⟩
  intro A m
  obtain ⟨au,ac,hit⟩ := (family_iff ..).mp m
  have ax : x ∉ A := fun z => (mem_erase.mp (au z)).1 rfl
  have ia : insert x A ∈ family U d [Q,P] := by
    refine (family_iff ..).mpr ⟨insert_subset (sub hx) (au.trans (erase_subset ..)),
      by rw [card_insert_of_notMem ax]; omega,?_⟩
    intro p hp z
    obtain ⟨no,dis⟩ := disjoint_insert_left.mp z
    simp at hp
    rcases hp with rfl|rfl
    · contradiction
    · exact hit _ (by simp) dis
  rw [fixOne_spec,ok _ ia (mem_insert_self ..),erase_insert ax]

theorem reverse_hits {U P Q : Items n} {d h : ℕ} (f : feasible U d h [Q,P]) :
    feasible U d h [P,Q] := by
  obtain ⟨s,k,ok⟩ := f
  refine ⟨s,k,?_⟩
  have e : family U d [P,Q] = family U d [Q,P] := by
    ext A
    simp only [family_iff,List.forall_mem_cons]
    tauto
  rw [e]
  exact ok
end GroupCutoff.Strategy
