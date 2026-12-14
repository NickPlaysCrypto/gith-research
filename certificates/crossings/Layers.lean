import History
open Finset
namespace GroupCutoff.Strategy.Layer
variable {n : ℕ} {U V B J A q : Items n} {ps : List (Items n)} {d m : ℕ}

/-- A transversal of the positive pools not already hit by J. V is the
exterior still available after all negative answers. -/
def Cover (V J : Items n) (ps : List (Items n)) (A : Items n) :=
  A ⊆ V ∧ ∀ p ∈ ps, Disjoint J p → ¬ Disjoint A p

def Live (V J : Items n) (ps : List (Items n)) (m : ℕ) :=
  ∃ A, Cover V J ps A ∧ A.card = m

theorem criterion : Live V J ps m ↔
    m ≤ V.card ∧ ∃ A, Cover V J ps A ∧ A.card ≤ m := by
  constructor
  · rintro ⟨A,h,rfl⟩
    exact ⟨card_le_card h.1,A,h,le_rfl⟩
  rintro ⟨sz,A,h,le⟩
  obtain ⟨C,ac,cv,cc⟩ := exists_subsuperset_card_eq h.1 le sz
  exact ⟨C,⟨cv,fun p a z e => h.2 p a z (Disjoint.mono_left ac e)⟩,cc⟩

theorem oneLayer (j : J ⊆ U ∩ B) :
    Live (U \ B) J ps m ↔
    ∃ D ∈ family U (J.card + m) ps, D ∩ B = J := by
  constructor
  · rintro ⟨A,h,c⟩
    have av := h.1
    rw [subset_sdiff] at av
    have jb : J ⊆ B := j.trans inter_subset_right
    have ja : Disjoint J A := Disjoint.mono_left jb av.2.symm
    refine ⟨J ∪ A,(family_iff ..).mpr ⟨union_subset (j.trans inter_subset_left) av.1,
        by rw [card_union_of_disjoint ja,c],?_⟩,?_⟩
    · intro p a z
      rw [disjoint_union_left] at z
      exact h.2 p a z.1 z.2
    ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun t => t.1.resolve_right (fun r => disjoint_left.mp av.2 r t.2),
      fun t => ⟨.inl t,jb t⟩⟩
  rintro ⟨D,f,e⟩
  obtain ⟨du,sz,hit⟩ := (family_iff ..).mp f
  refine ⟨D \ B,⟨sdiff_subset_sdiff du (Subset.refl _),?_⟩,?_⟩
  · intro p a z v
    apply hit p a
    apply disjoint_left.mpr
    intro x xd xp
    by_cases xb : x ∈ B
    · exact disjoint_left.mp z (e ▸ mem_inter.mpr ⟨xd,xb⟩) xp
    exact disjoint_left.mp v (mem_sdiff.mpr ⟨xd,xb⟩) xp
  have := card_sdiff_add_card_inter D B
  rw [e,sz] at this
  omega

/-- A positive answer with an available exterior site can kill a live
layer only at exact transversal number m, with all minima avoiding q. -/
theorem positiveLoss (live : Live V J ps m) (ext : ¬ Disjoint V q)
    (gone : ¬ Live V J (q::ps) m) :
    Disjoint J q ∧ ∀ A, Cover V J ps A → m ≤ A.card ∧ (A.card = m → Disjoint A q) := by
  have size := (criterion.mp live).1
  have jq : Disjoint J q := by
    by_contra t
    obtain ⟨A,a,c⟩ := live
    exact gone ⟨A,⟨a.1,by simp [t]; exact a.2⟩,c⟩
  refine ⟨jq,?_⟩
  intro A a
  constructor
  · by_contra! small
    obtain ⟨x,xv,xq⟩ := not_disjoint_iff.mp ext
    apply gone
    refine criterion.mpr ⟨size,insert x A,⟨insert_subset xv a.1,?_⟩,
      (card_insert_le ..).trans (by omega)⟩
    intro p b z
    rcases List.mem_cons.mp b with rfl|rest
    · exact not_disjoint_iff.mpr ⟨x,mem_insert_self ..,xq⟩
    exact fun t => a.2 p rest z (Disjoint.mono_left (subset_insert _ _) t)
  intro eq
  by_contra t
  apply gone
  refine ⟨A,⟨a.1,?_⟩,eq⟩
  intro p b z
  rcases List.mem_cons.mp b with rfl|rest
  · exact t
  exact a.2 p rest z

/-- For a negative answer missing J with enough exterior sites left,
loss means q hits every cover within budget. -/
theorem negativeLoss (room : m ≤ (V \ q).card) :
    ¬ Live (V \ q) J ps m ↔ ∀ A, Cover V J ps A → A.card ≤ m → ¬ Disjoint A q := by
  constructor
  · intro lost A h c e
    exact lost (criterion.mpr ⟨room,A,⟨subset_sdiff.mpr ⟨h.1,e⟩,h.2⟩,c⟩)
  rintro hit ⟨A,h,e⟩
  obtain ⟨u,z⟩ := subset_sdiff.mp h.1
  exact hit A ⟨u,h.2⟩ e.le z
/-- At loss there was a feasible exterior A of size m missing the new test,
and each member of A already had a private witness among earlier positives. -/
theorem privateWitnesses (live : Live V J ps m) (ext : ¬ Disjoint V q)
    (gone : ¬ Live V J (q::ps) m) :
    ∃ A, Cover V J ps A ∧ A.card = m ∧ Disjoint A q ∧
      ∀ x ∈ A, ∃ p ∈ ps, Disjoint J p ∧ A ∩ p = {x} := by
  have tight := (positiveLoss live ext gone).2
  obtain ⟨A,a,rfl⟩ := live
  refine ⟨A,a,rfl,(tight A a).2 rfl,?_⟩
  intro x xa
  have fail : ¬ Cover V J ps (A.erase x) := fun h =>
    (not_le_of_gt (card_erase_lt_of_mem xa)) (tight _ h).1
  have inside := (erase_subset x A).trans a.1
  unfold Cover at fail
  have b : ¬ ∀ p ∈ ps, Disjoint J p → ¬ Disjoint (A.erase x) p := fun h => fail ⟨inside,h⟩
  push Not at b
  obtain ⟨p,mem,j,z⟩ := b
  obtain ⟨y,ya,yp⟩ := not_disjoint_iff.mp (a.2 p mem j)
  have uniq (w) (wa : w ∈ A) (wp : w ∈ p) : w = x :=
    Classical.byContradiction fun ne => disjoint_left.mp z (mem_erase.mpr ⟨ne,wa⟩) wp
  have xy := uniq y ya yp
  subst y
  refine ⟨p,mem,j,?_⟩
  ext w
  simp only [mem_inter,mem_singleton]
  exact ⟨fun hw => uniq _ hw.1 hw.2,fun e => e.symm ▸ And.intro xa yp⟩

end GroupCutoff.Strategy.Layer
