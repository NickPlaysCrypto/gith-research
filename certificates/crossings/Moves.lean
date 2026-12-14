import Reserve
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 1500000
variable {n : ℕ} {s : State n} {q U V R B : Items n} {P T : Blocks n}

theorem narrow (h : Valid s) (p : P ⊆ s.p) (t : T ⊆ s.t)
    (inc : ∀ C ∈ P ∪ T, C ⊆ U) : Packed U P T := by
  have sub := union_subset_union p t
  exact ⟨fun C a => ⟨inc _ (mem_union_left _ a),(h.pack.pairs _ (p a)).2⟩,
    fun C a => ⟨inc _ (mem_union_right _ a),(h.pack.triples _ (t a)).2⟩,
    fun C a D b => h.pack.apart C (sub a) D (sub b)⟩

theorem addPair (h : Packed U P T) (inc : B ⊆ U) (size : B.card = 2)
    (fresh : ∀ C ∈ P ∪ T, Disjoint B C) : Packed U (insert B P) T := by
  refine ⟨?_,h.triples,?_⟩
  · intro C a
    rcases mem_insert.mp a with rfl | a
    · exact ⟨inc,size⟩
    exact h.pairs _ a
  · simp only [insert_union,mem_insert]
    rintro C (rfl|a) D (rfl|b) ne
    · contradiction
    · exact fresh D b
    · exact (fresh C a).symm
    · exact h.apart C a D b ne

theorem addTriple (h : Packed U P T) (inc : B ⊆ U) (size : 3 ≤ B.card)
    (fresh : ∀ C ∈ P ∪ T, Disjoint B C) : Packed U P (insert B T) := by
  refine ⟨h.pairs,?_,?_⟩
  · intro C a
    rcases mem_insert.mp a with rfl | a
    · exact ⟨inc,size⟩
    exact h.triples _ a
  · simp only [union_insert,mem_insert]
    rintro C (rfl|a) D (rfl|b) ne
    · contradiction
    · exact fresh D b
    · exact (fresh C a).symm
    · exact h.apart C a D b ne

theorem freshCard (fresh : ∀ C ∈ P, Disjoint B C) (pos : 0 < B.card) :
    (insert B P).card = P.card+1 := by
  apply card_insert_of_notMem
  intro a
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact disjoint_left.mp (fresh B a) hx hx

theorem fixMark (h : Valid s) {x : Fin n} (xu : x ∈ s.u) (xq : x ∈ q)
    (p : P ⊆ s.p) (t : T ⊆ s.t) (left : ∀ C ∈ P ∪ T, x ∉ C)
    (gone : ∀ C ∈ s.g, C ∈ P ∪ T ∨ x ∈ C)
    (e j : ℕ) (ok : T.card ≤ e) (total : P.card+e+1 = s.p.card+s.d)
    (mv : Move s.u s.t q true T j)
    (bill : s.p.card+W s.d s.b+T.card ≤ P.card+W e s.b+s.t.card+j) : Step s q := by
  have xf := disjoint_left.mp h.sep xu
  have len := h.size
  have spare := h.spare
  have sub := union_subset_union p t
  let r : State n := ⟨s.u.erase x,insert x s.f,P,T,e,s.b⟩
  have v : Valid r := by
    refine ⟨?_,narrow h p t ?_,ok,spare,?_⟩
    · exact disjoint_left.mpr fun y m z =>
        (mem_insert.mp z).elim (mem_erase.mp m).1 (disjoint_left.mp h.sep (mem_erase.mp m).2)
    · intro C a y yc
      exact mem_erase.mpr ⟨by intro he; subst y; exact left _ a yc,(sizes h (sub a)).1 yc⟩
    · change (s.u.erase x).card = P.card+e+s.b
      rw [card_erase_of_mem xu];omega
  refine ⟨r,true,j,v,mv,erase_subset ..,bill,?_⟩
  intro A ha
  obtain ⟨fa,au,ca,hit⟩ := ha
  change insert x s.f ⊆ A at fa
  have xa := fa (mem_insert_self ..)
  refine ⟨⟨(subset_insert ..).trans fa,?_,?_,?_⟩,not_disjoint_iff.mpr ⟨x,xa,xq⟩⟩
  · intro y hy
    rcases mem_union.mp (au hy) with m|m
    · exact mem_union_left _ (mem_erase.mp m).2
    rcases mem_insert.mp m with rfl|m
    · exact mem_union_left _ xu
    exact mem_union_right _ m
  · change A.card = (insert x s.f).card+P.card+e at ca
    rw [card_insert_of_notMem xf] at ca
    omega
  · intro C a
    exact (gone C a).elim (hit _) fun xc => not_disjoint_iff.mpr ⟨x,xa,xc⟩

theorem touchPair (h : Valid s) (rp : R ∈ s.p) (hit : ¬ Disjoint R q) : Step s q := by
  obtain ⟨x,xr,xq⟩ := not_disjoint_iff.mp hit
  have cp := card_erase_of_mem rp
  have pos := card_pos.mpr (show s.p.Nonempty from ⟨R,rp⟩)
  apply fixMark h ((h.pack.pairs _ rp).1 xr) xq (erase_subset R _) (Subset.refl _)
    _ _ s.d 1 h.marks (by omega) (.keep _ Subset.rfl) (by omega)
  · intro C a
    have ac : C ∈ s.g := union_subset_union (erase_subset R _) (Subset.refl _) a
    have ne : R ≠ C := by
      intro e; subst C
      rcases mem_union.mp a with m|m
      · exact (mem_erase.mp m).1 rfl
      have := (h.pack.pairs _ rp).2
      have := (h.pack.triples _ m).2
      omega
    exact disjoint_left.mp (h.pack.apart _ (mem_union_left _ rp) _ ac ne) xr
  · intro C a
    rcases mem_union.mp a with m|m
    · by_cases e : C = R
      · subst C; exact .inr xr
      exact .inl (mem_union_left _ (mem_erase.mpr ⟨e,m⟩))
    exact .inl (mem_union_right _ m)

theorem touchTriple (h : Valid s) (rt : R ∈ s.t) (hit : ¬ Disjoint R q)
    (one : (R ∩ q).card = 1)
    (cost : (s.b < 2*s.d ∨ s.b ≤ 2) ∨ 3 ≤ (s.u ∩ q).card ∨
      ∃ S ∈ s.t, S ≠ R ∧ (S ∩ q).card = 1) :
    Step s q := by
  obtain ⟨x,xr,xq⟩ := not_disjoint_iff.mp hit
  have ct := card_erase_of_mem rt
  have pos := card_pos.mpr (show s.t.Nonempty from ⟨R,rt⟩)
  have ma := h.marks
  have aux : ∃ j, Move s.u s.t q true (s.t.erase R) j ∧
      s.p.card+W s.d s.b+(s.t.erase R).card ≤ s.p.card+W (s.d-1) s.b+s.t.card+j := by
    rcases cost with c|c
    · refine ⟨1,.keep _ (erase_subset ..),?_⟩
      unfold W; split_ifs <;> omega
    refine ⟨2,.charge rt (not_disjoint_iff.mpr ⟨x,xr,xq⟩) one c,?_⟩
    clear c;unfold W; split_ifs <;> omega
  obtain ⟨j,mv,bill⟩ := aux
  apply fixMark h ((h.pack.triples _ rt).1 xr) xq (Subset.refl _) (erase_subset R _)
    _ _ (s.d-1) j (by omega) (by omega) mv bill
  · intro C a
    have ac : C ∈ s.g := union_subset_union (Subset.refl _) (erase_subset R _) a
    have ne : R ≠ C := by
      intro e; subst C
      rcases mem_union.mp a with m|m
      · have := (h.pack.pairs _ m).2
        have := (h.pack.triples _ rt).2
        omega
      exact (mem_erase.mp m).1 rfl
    exact disjoint_left.mp (h.pack.apart _ (mem_union_right _ rt) _ ac ne) xr
  · intro C a
    rcases mem_union.mp a with m|m
    · exact .inl (mem_union_left _ m)
    by_cases e : C = R
    · subst C; exact .inr xr
    exact .inl (mem_union_right _ (mem_erase.mpr ⟨e,m⟩))

end GroupCutoff.Strategy.Reserve
