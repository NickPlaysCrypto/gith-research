import TriangleWitness

open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h : ℕ} {U A D : Items n} {ps : List (Items n)}
  {cs : Finset (Items n)}

/-- Nonempty disjoint color classes. Unlisted sites have private colors. -/
structure Classes (U : Items n) (cs : Finset (Items n)) : Prop where
  live : ∀ D ∈ cs, D ⊆ U
  inhabited : ∀ D ∈ cs, D.Nonempty
  apart : ∀ D ∈ cs, ∀ E ∈ cs, D ≠ E → Disjoint D E

def decCost (cs : Finset (Items n)) := ∑ D ∈ cs, (D.card - 1)

def paints (cs : Finset (Items n)) (ps : List (Items n)) :=
  ∀ p ∈ ps, ∃ D ∈ cs, 2 ≤ (D ∩ p).card

/-- The other classes witness the remaining rows, even after deleting
all sites of this class from those rows. -/
def stripColor (D : Items n) (ps : List (Items n)) :=
  (ps.filter fun p => decide ((D ∩ p).card < 2)).map (fun p => p \ D)

theorem color_step (du : D ⊆ U) {y : Fin n} (yd : y ∈ D)
    (small : D.card - 1 ≤ d) (sol : feasible U d h ps) :
    feasible (U \ D.erase y) (d - (D.card-1)) (h - (D.card-1)) (stripColor D ps) := by
  obtain ⟨s,sh,ok⟩ := sol
  have safe : ∀ p ∈ stripColor D ps, Disjoint (D.erase y) p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact Disjoint.mono_left (erase_subset ..) (disjoint_left.mpr fun i hi iq => (mem_sdiff.mp iq).2 hi)
  have solve : ∀ X, guarded U D d 1 (stripColor D ps) X → s.result X = X := by
    rintro X ⟨m,holes⟩
    obtain ⟨xu,xd,hits⟩ := (family_iff ..).mp m
    apply ok
    refine (family_iff ..).mpr ⟨xu,xd,?_⟩
    intro p pp bad
    have sub : D ∩ p ⊆ D \ X := by
      intro i hi
      obtain ⟨id,ip⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨id,disjoint_right.mp bad ip⟩
    have few := (card_le_card sub).trans holes
    have mem : p \ D ∈ stripColor D ps :=
      List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨pp,decide_eq_true (by omega)⟩,rfl⟩
    exact hits _ mem (Disjoint.mono_right sdiff_subset bad)
  have e := card_erase_of_mem yd
  obtain ⟨t,ht,solt⟩ := guard_many (D.erase y) du (erase_subset ..) (by decide)
    (by omega) (by omega) safe s solve
  rw [e] at ht solt
  exact ⟨t,by omega,solt⟩

theorem color_extract (valid : Classes U cs) (paint : paints cs ps)
    (small : decCost cs ≤ d) (sol : feasible U d h ps) :
    ∃ V : Items n, V ⊆ U ∧ V.card + decCost cs = U.card ∧
      feasible V (d-decCost cs) (h-decCost cs) [] := by
  induction cs using Finset.induction_on generalizing U ps h d with
  | empty =>
    have nil : ps = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p pp
      obtain ⟨D,m,_⟩ := paint p pp
      simp at m
    exact ⟨U,Subset.refl _,by simp [decCost],by simpa [nil,decCost] using sol⟩
  | @insert D cs fresh ih =>
    have md : D ∈ insert D cs := mem_insert_self ..
    have du := valid.live _ md
    obtain ⟨y,yd⟩ := valid.inhabited _ md
    have sep : ∀ E ∈ cs, Disjoint E D := by
      intro E me
      exact valid.apart _ (mem_insert_of_mem me) _ md (by rintro rfl; contradiction)
    have val : Classes (U \ D.erase y) cs := by
      refine ⟨?_,fun E m => valid.inhabited _ (mem_insert_of_mem m),
        fun E m J k => valid.apart E (mem_insert_of_mem m) J (mem_insert_of_mem k)⟩
      intro E me
      exact subset_sdiff.mpr ⟨valid.live E (mem_insert_of_mem me),
        Disjoint.mono_right (erase_subset ..) (sep E me)⟩
    have rest : paints cs (stripColor D ps) := by
      intro p mp
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp mp
      obtain ⟨mq,few⟩ := List.mem_filter.mp m
      obtain ⟨E,me,two⟩ := paint q mq
      rcases mem_insert.mp me with rfl | live
      · exact False.elim ((not_lt_of_ge two) (of_decide_eq_true few))
      refine ⟨E,live,two.trans (card_le_card ?_)⟩
      intro i hi
      obtain ⟨ie,iq⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨ie,mem_sdiff.mpr ⟨iq,disjoint_left.mp (sep E live) ie⟩⟩
    have eq : decCost (insert D cs) = (D.card - 1) + decCost cs := sum_insert fresh
    rw [eq] at small ⊢
    obtain ⟨V,v,e,ok⟩ := ih val rest (by omega)
      (color_step du yd (by omega) sol)
    have cnt := card_sdiff_add_card_eq_card ((erase_subset y D).trans du)
    rw [card_erase_of_mem yd] at cnt
    exact ⟨V,v.trans sdiff_subset,by omega,by simpa only [Nat.sub_sub] using ok⟩

end GroupCutoff.Strategy.Global
