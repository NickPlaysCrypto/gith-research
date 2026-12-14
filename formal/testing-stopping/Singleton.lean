import Ceiling
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h k : ℕ} {U A : Items n} {F : Finset (Items n)}

/-- A subfamily having all positions of A fixed and only U available. -/
def slice (F : Finset (Items n)) (U A : Items n) (d : ℕ) :=
  ∀ X ∈ F, A ⊆ X ∧ X ⊆ U ∧ X.card = d

theorem slice_bound (s : slice F U A d) (nz : F.Nonempty) :
    A.card ≤ d ∧ d ≤ U.card ∧ F.card ≤ (U.card-A.card).choose (d-A.card) := by
  obtain ⟨W,hw⟩ := nz
  obtain ⟨aw,wu,wd⟩ := s W hw
  have a := card_le_card aw
  have c := card_le_card wu
  refine ⟨by omega,by omega,?_⟩
  rw [← card_sdiff_of_subset (aw.trans wu),← card_powersetCard]
  apply card_le_card_of_injOn (fun X => X \ A)
  · intro X hx
    obtain ⟨ax,xu,xd⟩ := s X hx
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff xu (Subset.refl _),
      by rw [card_sdiff_of_subset ax,xd]⟩
  · intro X hx V hv eq
    have a := sdiff_union_of_subset (s X hx).1
    have b := sdiff_union_of_subset (s V hv).1
    exact a.symm.trans ((congrArg (fun T => T ∪ A) eq).trans b)

theorem singleton_exists (nt : 1 < F.card) :
    ∃ i : Fin n, (∃ X ∈ F, i ∈ X) ∧ (∃ Y ∈ F, i ∉ Y) := by
  obtain ⟨X,hx,Y,hy,diff⟩ := one_lt_card.mp nt
  by_cases xy : X ⊆ Y
  · obtain ⟨i,iy,ix⟩ := not_subset.mp (show ¬ Y ⊆ X from fun a => diff (Subset.antisymm xy a))
    exact ⟨i,⟨Y,hy,iy⟩,⟨X,hx,ix⟩⟩
  obtain ⟨i,ix,iy⟩ := not_subset.mp xy
  exact ⟨i,⟨X,hx,ix⟩,⟨Y,hy,iy⟩⟩

theorem denial_nonempty (proof : Deny F h k) : F.Nonempty := by
  obtain ⟨T,gt⟩ := envelope proof
  by_contra e
  simp [not_nonempty_iff_eq_empty.mp e,mass,support] at gt

/-- Following only informative singleton questions forces a more precise
ceiling than the ambient population bound. Here m is the number of questions,
r the final fixed marks and u the final number of available positions. -/
theorem singleton_bound (proof : Deny F h k) (s : slice F U A d) :
    ∃ m r u : ℕ, m ≤ k ∧ A.card ≤ r ∧ r ≤ d ∧ d ≤ u ∧ u ≤ U.card ∧
      m + A.card + u ≤ r + U.card ∧
      2^h < 2^(m+r) * (u-r).choose (d-r) := by
  induction proof generalizing U A d with
  | @count F h k over =>
    obtain ⟨ad,du,b⟩ := slice_bound s (card_pos.mp ((show 0 < (2:ℕ)^h by positivity).trans over))
    refine ⟨0,A.card,U.card,by omega,le_rfl,ad,du,le_rfl,by omega,?_⟩
    exact (over.trans_le b).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  | @fibre F Y D q h k w cert over =>
    obtain ⟨T,tc,cap⟩ := fibre_support cert
      (Nat.pos_of_mul_pos_left ((show 0 < (2:ℕ)^h by positivity).trans over))
    have nonzero := (Nat.pos_of_mul_pos_left ((show 0 < (2:ℕ)^h by positivity).trans over)).trans_le cap
    have z : slice (support F T) U (A ∪ T) d := by
      intro X m
      obtain ⟨f,tx⟩ := mem_filter.mp m
      exact ⟨union_subset (s _ f).1 tx,(s _ f).2⟩
    obtain ⟨a,b,c⟩ := slice_bound z (card_pos.mp nonzero)
    have ar : A.card ≤ (A ∪ T).card := card_le_card subset_union_left
    have tr : T.card ≤ (A ∪ T).card := card_le_card subset_union_right
    refine ⟨0,_,_,Nat.zero_le _,ar,a,b,le_rfl,by omega,?_⟩
    exact over.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (cap.trans c))
  | @carry F G h k q step sub ih =>
    obtain ⟨Z,qz,lift⟩ := step.lift
    obtain ⟨X,hx⟩ := denial_nonempty sub
    have zu : Z ⊆ U := subset_union_right.trans (s _ (lift X hx).2).2.1
    have zd : Z.card ≤ d := by
      have u : Z.card ≤ (X ∪ Z).card := card_le_card subset_union_right
      rwa [(s _ (lift X hx).2).2.2] at u
    have t : slice G (U \ Z) (A \ Z) (d-Z.card) := by
      intro Y y
      obtain ⟨off,f⟩ := lift _ y
      obtain ⟨a,b,c⟩ := s _ f
      refine ⟨?_,subset_sdiff.mpr ⟨subset_union_left.trans b,off⟩,?_⟩
      · intro i m
        obtain ⟨ia,iz⟩ := mem_sdiff.mp m
        exact (mem_union.mp (a ia)).resolve_right iz
      · rw [card_union_of_disjoint off] at c; omega
    obtain ⟨m,r,u,mk,ar,rd,du,um,w,gt⟩ := ih t
    rw [card_sdiff_of_subset zu] at um w
    have ac : A.card ≤ (A \ Z).card + Z.card := by
      have b : A ⊆ (A \ Z) ∪ Z := by
        intro i a
        by_cases iz : i ∈ Z
        · exact mem_union_right _ iz
        · exact mem_union_left _ (mem_sdiff.mpr ⟨a,iz⟩)
      exact (card_le_card b).trans (card_union_le ..)
    have zc := card_le_card zu
    refine ⟨m,r+Z.card,u+Z.card,mk,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [show u+Z.card-(r+Z.card)=u-r by omega,show d-(r+Z.card)=d-Z.card-r by omega,pow_add (2:ℕ) h q]
    apply (Nat.mul_lt_mul_of_pos_right gt (show 0 < (2:ℕ)^q by positivity)).trans_le
    rw [mul_right_comm,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  | @split F h k nt side _ ih =>
    obtain ⟨i,⟨X,hx,ix⟩,⟨Y,hy,iy⟩⟩ := singleton_exists nt
    have iu := (s _ hx).2.1 ix
    have ia : i ∉ A := fun a => iy ((s _ hy).1 a)
    have go := @ih {i} ⟨Y,mem_filter.mpr ⟨hy,by simpa using iy⟩⟩
      ⟨X,mem_filter.mpr ⟨hx,by simpa⟩⟩
    by_cases sideQ : side {i} = true
    · have child : slice (F.filter fun X => Disjoint X {i}) (U.erase i) A d := by
        intro Z m
        obtain ⟨z,off⟩ := mem_filter.mp m
        have miss : i ∉ Z := by simpa using off
        exact ⟨(s _ z).1,fun j jz => mem_erase.mpr ⟨by rintro rfl; contradiction,
          (s _ z).2.1 jz⟩,(s _ z).2.2⟩
      obtain ⟨m,r,u,mk,ar,rd,du,um,w,gt⟩ := @go d (U.erase i) A (by simpa only [if_pos sideQ] using child)
      rw [card_erase_of_mem iu] at um w
      have := card_pos.mpr ⟨i,iu⟩
      refine ⟨m+1,r,u,by omega,ar,rd,du,by omega,by omega,?_⟩
      rw [show m+1+r=m+r+1 by omega,pow_succ',pow_succ',mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left gt (by decide)
    · have child : slice (F.filter fun X => ¬ Disjoint X {i}) U (insert i A) d := by
        intro Z m
        obtain ⟨z,hit⟩ := mem_filter.mp m
        have mem : i ∈ Z := by simpa using hit
        exact ⟨insert_subset mem (s _ z).1,(s _ z).2⟩
      obtain ⟨m,r,u,mk,ar,rd,du,um,w,gt⟩ := @go d U (insert i A) (by simpa only [if_neg sideQ] using child)
      rw [card_insert_of_notMem ia] at ar w
      refine ⟨m+1,r,u,by omega,by omega,rd,du,um,by omega,?_⟩
      rw [show m+1+r=m+r+1 by omega,pow_succ',pow_succ',mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left gt (by decide)

end GroupCutoff.Strategy.Global
