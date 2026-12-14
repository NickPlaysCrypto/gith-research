import Restart
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h a e : ℕ} {U A B : Items n} {ps : Finset (Items n)} {s : Strategy n}

theorem strip_fixed (v : Islands U A ps) (ok : atIslands s U A ps d) (small : A.card ≤ d) :
    feasible (U \ A) (d-A.card) s.height ps.toList := by
  let L := ps.toList ++ A.toList.map fun x => ({x} : Items n)
  have sol : feasible U d s.height L := by
    refine ⟨s,le_rfl,?_⟩
    intro X m
    obtain ⟨xu,xd,hits⟩ := (family_iff ..).mp m
    refine ok X ⟨xu,xd,?_,fun p mp =>
      hits p (List.mem_append.mpr (Or.inl (mem_toList.mpr mp)))⟩
    intro i ia
    have := hits {i} (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨i,mem_toList.mpr ia,rfl⟩)))
    simpa using this
  have rest : keepRows A L = ps.toList := by
    unfold keepRows L
    rw [List.filter_append]
    have first : (ps.toList.filter (fun p => decide (Disjoint A p))) = ps.toList := by
      apply List.filter_eq_self.mpr
      exact fun p mp => decide_eq_true (v.avoid p (mem_toList.mp mp)).symm
    rw [first]
    have last : ((A.toList.map fun x => ({x} : Items n)).filter
        (fun p => decide (Disjoint A p))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p m
      obtain ⟨mp,off⟩ := List.mem_filter.mp m
      obtain ⟨i,ia,rfl⟩ := List.mem_map.mp mp
      exact disjoint_left.mp (of_decide_eq_true off) (mem_toList.mp ia) (mem_singleton_self _)
    rw [last,List.append_nil]
  have res := preset v.fixed small sol
  rwa [rest] at res

theorem permute_rows {l r : List (Items n)} (same : ∀ p, p ∈ l ↔ p ∈ r)
    (ok : feasible U d h l) : feasible U d h r := by
  obtain ⟨t,k,g⟩ := ok
  refine ⟨t,k,?_⟩
  intro X m
  obtain ⟨u,sz,hits⟩ := (family_iff ..).mp m
  exact g X ((family_iff ..).mpr ⟨u,sz,fun p mp => hits p ((same p).mp mp)⟩)

theorem leave_one (v : Islands U ∅ (insert B ps)) (fresh : B ∉ ps)
    (sol : feasible U d h (B::ps.toList)) (small : ps.card < d) :
    ∃ V : Items n, B ⊆ V ∧ V.card + ps.card = U.card ∧
      feasible V (d-ps.card) (h-ps.card) [B] := by
  induction ps using Finset.induction_on generalizing U h d with
  | empty => exact ⟨U,v.live _ (mem_insert_self ..),by simp,by simpa using sol⟩
  | @insert p ps out ih =>
    have bp : B ≠ p := fun bad => fresh (mem_insert.mpr (Or.inl bad))
    have old : B ∉ ps := fun m => fresh (mem_insert_of_mem m)
    have mp : p ∈ insert B (insert p ps) := mem_insert_of_mem (mem_insert_self ..)
    have sub : insert B ps ⊆ insert B (insert p ps) := insert_subset_insert B (subset_insert ..)
    obtain ⟨x,xp,y,yp,ne⟩ := one_lt_card.mp
      (show 1 < p.card by have := v.wide p mp; omega)
    have xu := v.live p mp xp
    have sep : ∀ R ∈ insert B ps, x ∉ R := by
      intro R m
      have diff : p ≠ R := by
        rintro rfl
        exact (mem_insert.mp m).elim (Ne.symm bp) out
      exact disjoint_left.mp (v.apart p mp R (sub m) diff) xp
    have step : feasible U d h (p::B::ps.toList) := by
      apply permute_rows _ sol
      intro R
      simp [or_left_comm]
    have rule : ∀ R ∈ p::B::ps.toList, x ∈ R → y ∈ R := by
      intro R m k
      rcases List.mem_cons.mp m with rfl|m
      · exact yp
      exact False.elim (sep R (by simpa using m) k)
    have saved := dominates xu (v.live p mp yp) (Ne.symm ne) (by omega : 0 < d) rule step
    have clean : keepRows {x} (p::B::ps.toList) = B::ps.toList := by
      have tail : (B::ps.toList).filter (fun R => decide (Disjoint ({x} : Items n) R)) =
          B::ps.toList := by
        apply List.filter_eq_self.mpr
        exact fun R m => decide_eq_true (by simpa using sep R (by simpa using m))
      simpa only [keepRows,List.filter_cons,disjoint_singleton_left,xp,not_true_eq_false,
        decide_false,Bool.false_eq_true,if_false] using tail
    rw [clean] at saved
    have w : Islands (U \ {x}) ∅ (insert B ps) := by
      refine ⟨empty_subset _,?_,fun R m => v.wide R (sub m),by simp,
        fun R m T k => v.apart R (sub m) T (sub k)⟩
      intro R m
      exact subset_sdiff.mpr ⟨v.live R (sub m),by simpa using sep R m⟩
    rw [card_insert_of_notMem out] at small ⊢
    obtain ⟨V,bv,eq,ok⟩ := ih w old saved (by omega)
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr xu),card_singleton] at eq
    have := card_pos.mpr ⟨x,xu⟩
    exact ⟨V,bv,by omega,by simpa only [Nat.sub_sub,add_comm 1] using ok⟩

theorem spare_step (v : Islands U A ps) (ok : atIslands s U A ps d)
    (sz : a = A.card + ps.card) (ad : a < d)
    (live : ps.Nonempty) (room : 3*(d-a)+a+4 ≤ U.card)
    (lower : row n (d-a+1)) : ps.card + 3*(d-a) + 1 ≤ s.height := by
  obtain ⟨B,m⟩ := live
  have cnt := card_erase_of_mem m
  have pos := card_pos.mpr ⟨B,m⟩
  have val : Islands (U \ A) ∅ (insert B (ps.erase B)) := by
    rw [insert_erase m]
    exact ⟨empty_subset _,fun R mr => subset_sdiff.mpr ⟨v.live R mr,v.avoid R mr⟩,
      v.wide,by simp,v.apart⟩
  have clean : feasible (U \ A) (d-A.card) s.height (B::(ps.erase B).toList) := by
    apply permute_rows _ (strip_fixed v ok (by omega))
    intro R
    simp only [List.mem_cons,mem_toList,mem_erase]
    by_cases eq : R = B
    · simp [eq,m]
    tauto
  obtain ⟨V,bv,k,can⟩ := leave_one val (by simp) clean (by omega)
  rw [show d-A.card-(ps.erase B).card = d-a+1 by omega] at can
  have := card_sdiff_add_card_eq_card v.fixed
  have := restart bv (v.wide B m) (by omega) (by omega) lower can
  omega

end GroupCutoff.Strategy.Global
