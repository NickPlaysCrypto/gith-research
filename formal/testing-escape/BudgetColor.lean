import Color
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h a t : ℕ} {U A : Items n} {ps : List (Items n)}
  {cs : Finset (Items n)}

/-- Mark the selected sites for free. This step earns no saving in height. -/
theorem preset (au : A ⊆ U) (ad : A.card ≤ d) (sol : feasible U d h ps) :
    feasible (U \ A) (d-A.card) h (keepRows A ps) := by
  induction A using Finset.induction_on generalizing U d ps with
  | empty => simpa [keepRows] using sol
  | @insert x A fresh ih =>
    obtain ⟨xu,sub⟩ := insert_subset_iff.mp au
    rw [card_insert_of_notMem fresh] at ad ⊢
    have live : A ⊆ U.erase x := by
      intro i m
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,sub m⟩
    have step : feasible (U.erase x) (d-1) h (keepRows {x} ps) := by
      obtain ⟨s,b,ok⟩ := sol
      refine ⟨fixOne x s,(fixOne_height ..).trans b,?_⟩
      intro X m
      obtain ⟨u,e,hits⟩ := (family_iff ..).mp m
      have xX : x ∉ X := fun hx => (mem_erase.mp (u hx)).1 rfl
      have done : insert x X ∈ family U d ps := by
        refine (family_iff ..).mpr ⟨insert_subset xu (u.trans (erase_subset ..)),?_,?_⟩
        · rw [card_insert_of_notMem xX]; omega
        intro p mp off
        obtain ⟨xp,miss⟩ := disjoint_insert_left.mp off
        exact hits p (List.mem_filter.mpr ⟨mp,by simpa using xp⟩) miss
      rw [fixOne_spec,ok _ done,erase_insert xX]
    have v := ih live (by omega) step
    have e : U.erase x \ A = U \ insert x A := by
      ext i
      simp only [mem_erase,mem_sdiff,mem_insert]
      tauto
    have r : keepRows A (keepRows {x} ps) = keepRows (insert x A) ps := by
      simp [keepRows,List.filter_filter,disjoint_insert_left,and_comm]
    rwa [e,r,Nat.sub_sub,add_comm 1] at v

/-- Extra marks may be paid on the final unrestricted layer. Hence an
upper bound on color cost suffices, including when sites have been lost. -/
theorem pad_layer {q : ℕ} (qa : q ≤ a) (ad : a < d)
    (room : 3*(d-a)+2+(a-q) ≤ U.card) (lower : row n (d-a))
    (sol : feasible U (d-q) h []) : a-q + 3*(d-a) ≤ h := by
  obtain ⟨P,pu,sz⟩ := exists_subset_card_eq (show a-q ≤ U.card by omega)
  have sz' := card_sdiff_add_card_eq_card pu
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (U \ P).card by omega)
  obtain ⟨yu,yp⟩ := mem_sdiff.mp my
  have v := retained pu yu yp (by omega) (by simp [covered]) sol
  rw [sz,show d-q-(a-q)=d-a by omega] at v
  have := extend_row lower (show 3*(d-a)+2 ≤ (U \ P).card by omega) v
  omega

/-- The cost of a fixed site is three, while identifying two colors
costs two. Only the indicated smaller unrestricted row is required. -/
theorem mixed_bound (au : A ⊆ U) (val : Classes (U \ A) cs)
    (hit : paints cs (keepRows A ps)) (qa : A.card + decCost cs ≤ a)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (sol : feasible U d h ps) :
    a - A.card + 3*(d-a) ≤ h := by
  obtain ⟨V,_,e,ok⟩ := color_extract val hit (by omega) (preset au (by omega) sol)
  rw [Nat.sub_sub] at ok
  have card := card_sdiff_add_card_eq_card au
  have := pad_layer qa ad (by omega) lower ok
  omega

theorem mixed_escape (au : A ⊆ U) (val : Classes (U \ A) cs)
    (hit : paints cs (keepRows A ps)) (qa : A.card + decCost cs ≤ a)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (sol : feasible U d h ps) (budget : t+h+2 ≤ 3*d) :
    t+2 ≤ 2*a+A.card := by
  have := mixed_bound au val hit qa ad room lower sol
  omega

theorem chromatic_bound (val : Classes U cs) (hit : paints cs ps)
    (qa : decCost cs ≤ a) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (sol : feasible U d h ps) : a+3*(d-a) ≤ h := by
  simpa using mixed_bound (A := ∅) (empty_subset U) (by simpa using val)
    (by simpa [keepRows] using hit) (by simpa using qa) ad room lower sol

end GroupCutoff.Strategy.Global
