import Pool
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 3000000
variable {n : ℕ} {s : State n} {q R : Items n}

theorem dropFree (h : Valid s) (df : Disjoint q s.f)
    (free : ∀ C ∈ s.g, Disjoint C q) (small : (s.u ∩ q).card < s.b)
    (cost : W s.d s.b ≤ W s.d (s.b-(s.u ∩ q).card) + 1) : Step s q := by
  let r : State n := ⟨s.u \ q,s.f,s.p,s.t,s.d,s.b-(s.u ∩ q).card⟩
  have v : Valid r := by
    refine ⟨Disjoint.mono_left sdiff_subset h.sep,narrow h (Subset.refl _) (Subset.refl _) ?_,
      h.marks,?_,?_⟩
    · intro C a y yc
      exact mem_sdiff.mpr ⟨(sizes h a).1 yc,disjoint_left.mp (free C a) yc⟩
    · dsimp [r];omega
    · have := card_sdiff_add_card_inter s.u q
      have := h.size
      dsimp [r];omega
  refine ⟨r,false,1,v,.keep _ Subset.rfl,sdiff_subset,by dsimp [r];omega,?_⟩
  intro A a
  refine ⟨⟨a.1,a.2.1.trans (union_subset_union sdiff_subset (Subset.refl _)),a.2.2.1,
    a.2.2.2⟩,?_⟩
  apply disjoint_left.mpr
  intro x xa xq
  exact (mem_union.mp (a.2.1 xa)).elim (fun m => (mem_sdiff.mp m).2 xq)
    (fun m => disjoint_left.mp df xq m)

theorem allFree (h : Valid s) (df : Disjoint q s.f) (free : ∀ C ∈ s.g, Disjoint C q) :
    Step s q := by
  have mk := h.marks
  by_cases eq : s.d = s.t.card
  · apply still h false
    intro A a
    apply disjoint_left.mpr
    intro x xa xq
    have xu := (mem_union.mp (a.2.1 xa)).resolve_right (disjoint_left.mp df xq)
    obtain ⟨R,rg,xr⟩ := saturated h eq a x xu xa
    exact disjoint_left.mp (free R rg) xr xq
  have more : s.t.card < s.d := by omega
  have spare := h.spare
  have fresh : ∀ B ⊆ s.u ∩ q, ∀ C ∈ s.g, Disjoint B C :=
    fun _ sb C a => Disjoint.mono_left (sb.trans inter_subset_right) (free C a).symm
  by_cases large : 3 ≤ (s.u ∩ q).card
  · exact storeTriple h more rfl large (fresh _ Subset.rfl)
  by_cases two : (s.u ∩ q).card = 2
  · by_cases dense : s.b ≤ 2*s.d
    · apply makePair (B := s.u ∩ q) (D := ∅) h (Subset.refl _) more (empty_subset _)
        (by rw [card_empty];exact h.spare) (by simp)
        (by rw [sdiff_empty];exact inter_subset_left) two (fresh _ Subset.rfl)
        (fun _ m => .inl m) (.inl ⟨rfl,inter_subset_right⟩)
      simp only [card_empty,Nat.sub_zero]
      unfold W;split_ifs <;> omega
    apply dropFree h df free (by omega)
    unfold W;split_ifs <;> omega
  by_cases take : (s.u ∩ q).card < s.b
  · apply dropFree h df free take
    unfold W;split_ifs <;> omega
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (s.u ∩ q).card by omega)
  obtain ⟨xu,xq⟩ := mem_inter.mp m
  apply fixMark h xu xq (Subset.refl _) (Subset.refl _) _ (fun _ a => .inl a)
    (s.d-1) 1 (by omega) (by omega) (.keep _ Subset.rfl)
  · unfold W;split_ifs <;> omega
  · exact fun C a xc => disjoint_left.mp (free _ a) xc xq

theorem advance (h : Valid s) (q : Items n) : Step s q := by
  classical
  by_cases touch : ¬ Disjoint q s.f
  · apply still h true
    exact fun _ a z => touch (Disjoint.mono_right a.1 z.symm)
  have df := not_not.mp touch
  by_cases pair : ∃ R ∈ s.p, ¬ Disjoint R q
  · obtain ⟨R,rp,hit⟩ := pair
    exact touchPair h rp hit
  push Not at pair
  by_cases large : ∃ R ∈ s.t, 2 ≤ (R ∩ q).card
  · obtain ⟨R,rt,two⟩ := large
    exact inner h rt two
  push Not at large
  have unique : ∀ R ∈ s.t, ¬ Disjoint R q → (R ∩ q).card = 1 := by
    intro R rt hit
    obtain ⟨x,xr,xq⟩ := not_disjoint_iff.mp hit
    have := card_pos.mpr (show (R ∩ q).Nonempty from ⟨x,mem_inter.mpr ⟨xr,xq⟩⟩)
    have := large _ rt
    omega
  by_cases tri : ∃ R ∈ s.t, ¬ Disjoint R q
  · obtain ⟨R,rt,hit⟩ := tri
    have one := unique _ rt hit
    by_cases cost : (s.b < 2*s.d ∨ s.b ≤ 2) ∨ 3 ≤ (s.u ∩ q).card ∨
        ∃ S ∈ s.t, S ≠ R ∧ (S ∩ q).card = 1
    · exact touchTriple h rt hit one cost
    apply trim h rt one df
    · intro C a
      rcases mem_union.mp a with p|t
      · exact pair C p
      obtain ⟨ne,ct⟩ := mem_erase.mp t
      exact not_not.mp fun ht => cost (.inr (.inr ⟨C,ct,ne,unique C ct ht⟩))
    · omega
  push Not at tri
  exact allFree h df fun C a => (mem_union.mp a).elim (pair C) (tri C)

end GroupCutoff.Strategy.Reserve
