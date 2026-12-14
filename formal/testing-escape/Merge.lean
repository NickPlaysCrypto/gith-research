import BudgetColor
open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {U D E p : Items n} {cs ds : Finset (Items n)}
  {x y z : Fin n} {ps : List (Items n)}

def fullColor (U : Items n) (cs : Finset (Items n)) :=
  Classes U cs ∧ ∀ x ∈ U, ∃ D ∈ cs, x ∈ D

def coarser (cs ds : Finset (Items n)) := ∀ D ∈ cs, ∃ E ∈ ds, D ⊆ E

def sameColor (cs : Finset (Items n)) (x y : Fin n) :=
  ∃ D ∈ cs, x ∈ D ∧ y ∈ D

theorem merge_classes (val : fullColor U cs) (dc : D ∈ cs) (ec : E ∈ cs) :
    ∃ ds, fullColor U ds ∧ coarser cs ds ∧ decCost ds ≤ decCost cs+1 ∧
      ∃ C ∈ ds, D ⊆ C ∧ E ⊆ C := by
  by_cases eq : D = E
  · subst E
    exact ⟨cs,val,fun C m => ⟨C,m,Subset.refl _⟩,by omega,D,dc,Subset.refl _,Subset.refl _⟩
  let r := (cs.erase D).erase E
  let ds := insert (D ∪ E) r
  have rm : ∀ C ∈ r, C ∈ cs ∧ C ≠ D ∧ C ≠ E := by
    intro C cm
    simpa only [r,mem_erase,and_assoc,and_left_comm,and_comm] using cm
  have apart (C : Items n) (cm : C ∈ r) : Disjoint C (D ∪ E) := by
    obtain ⟨mc,cd,ce⟩ := rm C cm
    exact disjoint_union_right.mpr ⟨val.1.apart _ mc _ dc cd,val.1.apart _ mc _ ec ce⟩
  have valid : Classes U ds := by
    constructor
    · intro C cm
      rcases mem_insert.mp cm with rfl|m
      · exact union_subset (val.1.live _ dc) (val.1.live _ ec)
      · exact val.1.live _ (rm _ m).1
    · intro C cm
      rcases mem_insert.mp cm with rfl|m
      · exact (val.1.inhabited _ dc).mono subset_union_left
      · exact val.1.inhabited _ (rm _ m).1
    · intro C cm J jm ne
      rcases mem_insert.mp cm with rfl|m <;> rcases mem_insert.mp jm with rfl|k
      · contradiction
      · exact (apart _ k).symm
      · exact apart _ m
      · exact val.1.apart _ (rm _ m).1 _ (rm _ k).1 ne
  have coarse : coarser cs ds := by
    intro C cm
    by_cases cd : C = D
    · subst C; exact ⟨_,mem_insert_self ..,subset_union_left⟩
    by_cases ce : C = E
    · subst C; exact ⟨_,mem_insert_self ..,subset_union_right⟩
    exact ⟨C,mem_insert_of_mem (mem_erase.mpr ⟨ce,mem_erase.mpr ⟨cd,cm⟩⟩),Subset.refl _⟩
  refine ⟨ds,⟨valid,?_⟩,coarse,?_,_,mem_insert_self ..,subset_union_left,subset_union_right⟩
  · intro i iu
    obtain ⟨C,cm,ic⟩ := val.2 _ iu
    obtain ⟨J,jm,cj⟩ := coarse _ cm
    exact ⟨J,jm,cj ic⟩
  · have fresh : D ∪ E ∉ r := by
      intro m
      obtain ⟨i,id⟩ := val.1.inhabited _ dc
      exact disjoint_left.mp (apart _ m) (mem_union_left _ id) (mem_union_left _ id)
    have es : E ∈ cs.erase D := mem_erase.mpr ⟨Ne.symm eq,ec⟩
    have a : decCost (cs.erase D) + (D.card-1) = decCost cs :=
      sum_erase_add cs (fun C => C.card-1) dc
    have b : decCost r + (E.card-1) = decCost (cs.erase D) :=
      sum_erase_add (cs.erase D) (fun C => C.card-1) es
    have c : decCost ds = ((D ∪ E).card-1) + decCost r := sum_insert fresh
    rw [card_union_of_disjoint (val.1.apart D dc E ec eq)] at c
    omega

theorem paint_merge (val : fullColor U cs) (hit : paints cs ps)
    (xp : x ∈ U ∩ p) (yp : y ∈ U ∩ p) (xy : x ≠ y) :
    ∃ ds, fullColor U ds ∧ paints ds (p::ps) ∧ decCost ds ≤ decCost cs+1 ∧
      ∀ z, sameColor cs y z → sameColor ds x z := by
  obtain ⟨D,dc,xd⟩ := val.2 _ (mem_inter.mp xp).1
  obtain ⟨E,ec,ye⟩ := val.2 _ (mem_inter.mp yp).1
  obtain ⟨ds,v,co,le,C,cm,cd,ce⟩ := merge_classes val dc ec
  refine ⟨ds,v,?_,le,?_⟩
  · intro q mq
    rcases List.mem_cons.mp mq with rfl|m
    · exact ⟨C,cm,one_lt_card.mpr ⟨x,mem_inter.mpr ⟨cd xd,(mem_inter.mp xp).2⟩,
        y,mem_inter.mpr ⟨ce ye,(mem_inter.mp yp).2⟩,xy⟩⟩
    obtain ⟨J,jm,k⟩ := hit q m
    obtain ⟨W,mw,jw⟩ := co J jm
    exact ⟨W,mw,k.trans (card_le_card (inter_subset_inter jw (Subset.refl _)))⟩
  · rintro z ⟨J,jm,yj,zj⟩
    have eq : J = E := by
      by_contra ne
      exact disjoint_left.mp (val.1.apart J jm E ec ne) yj ye
    subst J
    exact ⟨C,cm,cd xd,ce zj⟩

theorem paint_all (wide : ∀ p ∈ ps, 2 ≤ (U ∩ p).card) :
    ∃ cs, fullColor U cs ∧ paints cs ps ∧ decCost cs ≤ ps.length := by
  induction ps with
  | nil =>
    let cs := U.image fun i => ({i} : Items n)
    have single : ∀ D ∈ cs, ∃ i ∈ U, ({i} : Items n) = D := fun _ m => mem_image.mp m
    refine ⟨cs,⟨⟨?_,?_,?_⟩,?_⟩,by simp [paints],?_⟩
    · intro D m
      obtain ⟨i,iu,rfl⟩ := single D m
      exact singleton_subset_iff.mpr iu
    · intro D m
      obtain ⟨i,_,rfl⟩ := single D m
      exact singleton_nonempty _
    · intro D md E me ne
      obtain ⟨i,_,rfl⟩ := single D md
      obtain ⟨j,_,rfl⟩ := single E me
      simpa using ne
    · exact fun x xu => ⟨{x},mem_image.mpr ⟨x,xu,rfl⟩,mem_singleton_self _⟩
    · apply Nat.le_of_eq
      apply sum_eq_zero
      intro D m
      obtain ⟨i,_,rfl⟩ := single D m
      simp
  | cons p ps ih =>
    obtain ⟨cs,v,h,l⟩ := ih (fun q m => wide q (List.mem_cons_of_mem _ m))
    obtain ⟨x,xp,y,yp,xy⟩ := one_lt_card.mp (wide p List.mem_cons_self)
    obtain ⟨ds,w,g,t,_⟩ := paint_merge v h xp yp xy
    exact ⟨ds,w,g,t.trans (Nat.add_le_add_right l 1)⟩

end GroupCutoff.Strategy.Global
