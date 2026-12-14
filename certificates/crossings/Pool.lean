import Moves
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 3000000
variable {n : ℕ} {s : State n} {q R B D : Items n} {T : Blocks n}

theorem storeTriple (h : Valid s) (more : s.t.card < s.d)
    (eq : B = s.u ∩ q) (size : 3 ≤ B.card)
    (fresh : ∀ C ∈ s.g, Disjoint B C) : Step s q := by
  have bq : B ⊆ q := eq ▸ inter_subset_right
  have bu : B ⊆ s.u := eq ▸ inter_subset_left
  have ft : ∀ C ∈ s.t, Disjoint B C := fun C m => fresh C (mem_union_right _ m)
  have ct := freshCard ft (by omega)
  let r : State n := ⟨s.u,s.f,s.p,insert B s.t,s.d,s.b⟩
  have v : Valid r := ⟨h.sep,addTriple h.pack bu size fresh,
    show (insert B s.t).card ≤ s.d by omega,h.spare,h.size⟩
  refine ⟨r,true,1,v,.store eq size ft,Subset.rfl,by dsimp [r]; omega,?_⟩
  intro A a
  have hit := a.2.2.2
  exact ⟨⟨a.1,a.2.1,a.2.2.1,fun C m => hit C (union_subset_union
    (Subset.refl _) (subset_insert B _) m)⟩,fun z =>
    hit B (mem_union_right _ (mem_insert_self ..)) (Disjoint.mono_right bq z)⟩

theorem makePair (h : Valid s) (sub : T ⊆ s.t) (more : T.card < s.d)
    (du : D ⊆ s.u) (db : D.card < s.b)
    (pr : ∀ C ∈ s.p ∪ T, Disjoint C D)
    (br : B ⊆ s.u \ D) (size : B.card = 2) (fresh : ∀ C ∈ s.p ∪ T, Disjoint B C)
    (rep : ∀ C ∈ s.t, C ∈ T ∨ B ⊆ C)
    (resp : (D = ∅ ∧ B ⊆ q) ∨ (D = s.u ∩ q ∧ Disjoint q s.f))
    (bill : W s.d s.b + T.card ≤ W (s.d-1) (s.b-D.card) + s.t.card + 2) :
    Step s q := by
  have cp := freshCard (P := s.p) (B := B) (fun C m => fresh C (mem_union_left _ m)) (by omega)
  have old : Packed (s.u \ D) s.p T := by
    apply narrow h Subset.rfl sub
    intro C m x xc
    have a : C ∈ s.g := union_subset_union (Subset.refl _) sub m
    exact mem_sdiff.mpr ⟨(sizes h a).1 xc,disjoint_left.mp (pr C m) xc⟩
  let r : State n := ⟨s.u \ D,s.f,insert B s.p,T,s.d-1,s.b-D.card⟩
  have v : Valid r := by
    refine ⟨Disjoint.mono_left sdiff_subset h.sep,addPair old br size fresh,?_,?_,?_⟩
    · dsimp [r];omega
    · dsimp [r];omega
    · dsimp [r];rw [card_sdiff_of_subset du];have := h.size;omega
  have cost : s.p.card + W s.d s.b + r.t.card ≤ r.p.card + W r.d r.b + s.t.card + 1 := by
    dsimp [r];omega
  have hit : ∀ A, r.admits A → s.admits A ∧ ¬ Disjoint A B := by
    intro A a
    have hb := a.2.2.2 B (mem_union_left _ (mem_insert_self ..))
    refine ⟨⟨a.1,a.2.1.trans (union_subset_union sdiff_subset (Subset.refl _)),?_,?_⟩,hb⟩
    · have k := a.2.2.1;dsimp [r] at k;omega
    · intro C m
      rcases mem_union.mp m with p|t
      · exact a.2.2.2 _ (mem_union_left _ (mem_insert_of_mem p))
      rcases rep _ t with t|bc
      · exact a.2.2.2 _ (mem_union_right _ t)
      exact fun z => hb (Disjoint.mono_right bc z)
  rcases resp with ⟨_,bq⟩|⟨eq,df⟩
  · exact ⟨r,true,1,v,.keep _ sub,sdiff_subset,cost,fun A a =>
      ⟨(hit _ a).1,fun z => (hit _ a).2 (Disjoint.mono_right bq z)⟩⟩
  refine ⟨r,false,1,v,.keep _ sub,sdiff_subset,cost,fun A a => ⟨(hit _ a).1,?_⟩⟩
  apply disjoint_left.mpr
  intro x xa xq
  rcases mem_union.mp (a.2.1 xa) with m|m
  · exact (mem_sdiff.mp m).2 (eq.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp m).1,xq⟩)
  exact disjoint_left.mp df xq m

theorem inner (h : Valid s) (rt : R ∈ s.t) (two : 2 ≤ (R ∩ q).card) : Step s q := by
  obtain ⟨B,bc,sz⟩ := exists_subset_card_eq two
  have br := bc.trans inter_subset_left
  have ct := card_erase_of_mem rt
  have tpos := card_pos.mpr (show s.t.Nonempty from ⟨R,rt⟩)
  have md := h.marks
  apply makePair (B := B) (D := ∅) h (erase_subset R _) (by omega) (empty_subset _)
    (by rw [card_empty]; exact h.spare) (by simp) (by simpa using br.trans (h.pack.triples _ rt).1)
    sz _ _ (.inl ⟨rfl,bc.trans inter_subset_right⟩)
  · simp only [card_empty,Nat.sub_zero]; unfold W;split_ifs <;> omega
  · intro C m
    have ac : C ∈ s.g := union_subset_union (Subset.refl _) (erase_subset R _) m
    have ne : R ≠ C := by
      rintro rfl
      rcases mem_union.mp m with a|a
      · have := (h.pack.pairs _ a).2
        have := (h.pack.triples _ rt).2
        omega
      exact (mem_erase.mp a).1 rfl
    exact Disjoint.mono_left br (h.pack.apart _ (mem_union_right _ rt) _ ac ne)
  · intro C m
    by_cases e : C = R
    · subst C;exact .inr br
    exact .inl (mem_erase.mpr ⟨e,m⟩)

theorem trim (h : Valid s) (rt : R ∈ s.t) (one : (R ∩ q).card = 1)
    (df : Disjoint q s.f) (pr : ∀ C ∈ s.p ∪ s.t.erase R, Disjoint C q)
    (budget : 2 < s.b ∧ (s.u ∩ q).card ≤ 2) : Step s q := by
  have ct := card_erase_of_mem rt
  have tpos := card_pos.mpr (show s.t.Nonempty from ⟨R,rt⟩)
  have md := h.marks
  have sz : 2 ≤ (R \ q).card := by
    have := card_sdiff_add_card_inter R q
    have := (h.pack.triples _ rt).2
    omega
  obtain ⟨B,bc,bz⟩ := exists_subset_card_eq sz
  apply makePair (B := B) (D := s.u ∩ q) h (erase_subset R _) (by omega)
    inter_subset_left (by omega) (fun C a => Disjoint.mono_right inter_subset_right (pr C a))
    (bc.trans (sdiff_subset_sdiff (h.pack.triples _ rt).1 inter_subset_right)) bz _ _ (.inr ⟨rfl,df⟩)
  · unfold W;split_ifs <;> omega
  · intro C m
    have ac : C ∈ s.g := union_subset_union (Subset.refl _) (erase_subset R _) m
    have ne : R ≠ C := by
      intro e;subst C
      exact not_disjoint_iff.mpr (by
        obtain ⟨x,xm⟩ := card_pos.mp (show 0 < (R ∩ q).card by omega)
        exact ⟨x,mem_inter.mp xm⟩) (pr _ m)
    exact Disjoint.mono_left (bc.trans sdiff_subset) (h.pack.apart _ (mem_union_right _ rt) _ ac ne)
  · intro C m
    by_cases e : C = R
    · subst C;exact .inr (bc.trans sdiff_subset)
    exact .inl (mem_erase.mpr ⟨e,m⟩)
end GroupCutoff.Strategy.Reserve
