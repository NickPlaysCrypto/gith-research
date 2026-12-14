import Budget

open Finset
namespace GroupCutoff.Strategy.Global
variable {n h k d q : ℕ} {T Z D : Items n} {F G Y : Finset (Items n)} {w : Items n → ℕ}

def support (F : Finset (Items n)) (T : Items n) := F.filter fun X => T ⊆ X
def mass (F : Finset (Items n)) (T : Items n) := 2^T.card * (support F T).card

theorem mass_mono (sub : F ⊆ G) (T : Items n) : mass F T ≤ mass G T := by
  apply Nat.mul_le_mul_left
  apply card_le_card
  exact fun _ m => mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem fibre_support (cert : Robust F D Y q w) (over : 0 < ∑ y ∈ Y, w y) :
    ∃ T : Items n, T.card = q ∧ (∑ y ∈ Y, w y) ≤ (support F T).card := by
  have qa : q ≤ D.card := by
    by_contra! h
    have eq : ∑ y ∈ Y, w y = 0 := by
      apply sum_eq_zero
      intro y hy
      by_contra bad
      obtain ⟨X,m⟩ := card_pos.mp ((Nat.pos_of_ne_zero bad).trans_le
        (cert y hy D (Subset.refl _) h.le))
      exact (mem_filter.mp m).2.2.1 (mem_filter.mp m).2.2.2
    omega
  obtain ⟨T,td,tc⟩ := exists_subset_card_eq qa
  refine ⟨T,tc,total (A := D) (q := 0) ?_⟩
  intro y hy V _ vz
  apply (cert y hy T td tc.le).trans
  apply card_le_card
  intro X m
  obtain ⟨f,eq,miss,tx⟩ := mem_filter.mp m
  have e : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero vz)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨f,tx⟩,eq,miss,e ▸ empty_subset _⟩

theorem lift_mass (step : Transfer F G q) (pos : 0 < mass G T) :
    ∃ R : Items n, 2^q * mass G T ≤ mass F R := by
  obtain ⟨Z,qz,lift⟩ := step.lift
  have nz : (support G T).Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨A,am⟩ := nz
  obtain ⟨ag,ta⟩ := mem_filter.mp am
  have tz := Disjoint.mono_left ta (lift A ag).1
  have size : (support G T).card ≤ (support F (T ∪ Z)).card := by
    apply card_le_card_of_injOn (fun X => X ∪ Z)
    · intro X f
      obtain ⟨xg,tx⟩ := mem_filter.mp f
      exact mem_filter.mpr ⟨(lift X xg).2,union_subset_union tx (Subset.refl _)⟩
    · intro X m V a eq
      have xz := (lift X (mem_filter.mp m).1).1
      have vz := (lift V (mem_filter.mp a).1).1
      have v := congrArg (fun L : Items n => L \ Z) eq
      simpa only [union_sdiff_distrib,sdiff_self,bot_eq_empty,union_empty,sdiff_eq_self_of_disjoint xz,
        sdiff_eq_self_of_disjoint vz] using v
  refine ⟨T ∪ Z,?_⟩
  rw [mass,mass,← mul_assoc,← pow_add,card_union_of_disjoint tz]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) size

theorem split_exists (nt : 1 < F.card) :
    ∃ Q : Items n, (F.filter fun X => Disjoint X Q).Nonempty ∧
        (F.filter fun X => ¬ Disjoint X Q).Nonempty := by
  obtain ⟨X,hx,Y,hy,diff⟩ := one_lt_card.mp nt
  by_cases xy : X ⊆ Y
  · obtain ⟨i,iy,ix⟩ := not_subset.mp (show ¬ Y ⊆ X from fun a => diff (Subset.antisymm xy a))
    exact ⟨{i},⟨X,mem_filter.mpr ⟨hx,by simpa using ix⟩⟩,⟨Y,mem_filter.mpr ⟨hy,by simpa⟩⟩⟩
  obtain ⟨i,ix,iy⟩ := not_subset.mp xy
  exact ⟨{i},⟨Y,mem_filter.mpr ⟨hy,by simpa using iy⟩⟩,⟨X,mem_filter.mpr ⟨hx,by simpa⟩⟩⟩

/-- No sequence of transfers or fibre estimates avoids a common
fixed-support obstruction. Only actual split levels contribute 2^k. -/
theorem envelope (proof : Deny F h k) : ∃ T : Items n, 2^h < 2^k * mass F T := by
  induction proof with
  | @count F h k over =>
    have one : 0 < (2:ℕ)^k := by positivity
    refine ⟨∅,over.trans_le ?_⟩
    simpa [mass,support] using Nat.mul_le_mul_right F.card (show 1 ≤ 2^k by omega)
  | @fibre F Y D q h k w cert over =>
    have nz := Nat.pos_of_mul_pos_left ((show 0 < (2:ℕ)^h by positivity).trans over)
    obtain ⟨T,tc,le⟩ := fibre_support cert nz
    refine ⟨T,over.trans_le ?_⟩
    rw [mass,tc]
    exact (Nat.mul_le_mul_left _ le).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | @carry F G h k q step _ ih =>
    obtain ⟨T,gt⟩ := ih
    have nz := Nat.pos_of_mul_pos_left ((show 0 < (2:ℕ)^h by positivity).trans gt)
    obtain ⟨R,le⟩ := lift_mass step nz
    refine ⟨R,?_⟩
    rw [pow_add]
    apply (Nat.mul_lt_mul_of_pos_right gt (show 0 < (2:ℕ)^q by positivity)).trans_le
    rw [mul_assoc, mul_comm (mass G T)]
    exact Nat.mul_le_mul_left _ le
  | @split F h k nt side _ ih =>
    obtain ⟨Q,a,b⟩ := split_exists nt
    obtain ⟨T,gt⟩ := ih Q a b
    refine ⟨T,?_⟩
    rw [pow_succ',pow_succ',mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    apply gt.trans_le
    apply Nat.mul_le_mul_left
    apply mass_mono
    split <;> exact filter_subset _ _

theorem support_limit {B : Items n} (T : Items n) (d : ℕ) :
    (support (family univ d [B]) T).card ≤ (n-T.card).choose (d-T.card) := by
  let q := T.card
  have tc : T.card = q := rfl
  change _ ≤ (n-q).choose (d-q)
  let L := ((univ : Items n) \ T).powersetCard (d-q)
  have sz : L.card = (n-q).choose (d-q) := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),tc,card_fin]
  rw [← sz]
  apply card_le_card_of_injOn (fun X => X \ T)
  · intro X m
    obtain ⟨xf,tx⟩ := mem_filter.mp m
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    · rw [card_sdiff_of_subset tx,tc,((family_iff ..).mp xf).2.1]
  · intro X hx Z hz eq
    have a := sdiff_union_of_subset (mem_filter.mp hx).2
    have b := sdiff_union_of_subset (mem_filter.mp hz).2
    exact a.symm.trans ((congrArg (fun D => D ∪ T) eq).trans b)

theorem triple_mass {B : Items (3*d+2)} (hb : B.card = 3) (T : Items (3*d+2)) :
    mass (family univ d [B]) T ≤ (family univ d [B]).card := by
  by_cases empty : T = ∅
  · simp [mass,support,empty]
  by_cases nz : ¬ (support (family univ d [B]) T).Nonempty
  · simp [mass,not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨X,m⟩ := not_not.mp nz
  obtain ⟨xf,tx⟩ := mem_filter.mp m
  have qd := card_le_card tx
  rw [((family_iff ..).mp xf).2.1] at qd
  have qt := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨q,cq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt qt)
  apply le_trans (Nat.mul_le_mul_left _ (support_limit (B := B) T d))
  apply le_trans _ (triple_floor d (by omega) B hb)
  rw [cq,pow_succ',mul_assoc,show 3*d+2-(q+1)=3*d+1-q by omega,show d-(q+1)=d-1-q by omega]
  exact Nat.mul_le_mul_left _ (thin _ _ _ (by omega) (by omega))

theorem required_splits {B : Items (3*d+2)} (hb : B.card = 3)
    (proof : Deny (family univ d [B]) h k) :
    2^h < 2^k * (family univ d [B]).card := by
  obtain ⟨T,gt⟩ := envelope proof
  exact gt.trans_le (Nat.mul_le_mul_left _ (triple_mass hb T))

end GroupCutoff.Strategy.Global
