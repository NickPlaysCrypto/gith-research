import Pivot

open Finset
namespace GroupCutoff.Strategy.Global
variable {n d b : ℕ} {U D P : Items n} {ps : List (Items n)} {x : Fin n}

/-- Permit at most b missing sites in the block. -/
def guarded (U D : Items n) (d b : ℕ) (ps : List (Items n)) (A : Items n) :=
  A ∈ family U d ps ∧ (D \ A).card ≤ b

theorem swap_stable (A : Items n) (x y : Fin n) (ax : x ∈ A) (ay : y ∈ A) :
    permute (Sw x y) A = A := by
  ext i
  rw [swap_mem,Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

theorem guard_flex (du : D ⊆ U) (xd : x ∈ D) (pos : 0 < b)
    (safe : ∀ p ∈ ps, x ∉ p) : Flexible (guarded U D d b ps) D x := by
  refine ⟨xd,?_,?_⟩
  · rintro A ⟨f,w⟩ ax y yd
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp f
    have stable := swap_stable D x y xd yd
    refine ⟨(family_iff ..).mpr ⟨?_,by rw [permute,card_map,ac],?_⟩,?_⟩
    · conv => rhs; rw [← swap_stable U x y (du xd) (du yd)]
      exact map_subset_map.mpr au
    · intro p hp
      obtain ⟨i,ia,ip⟩ := not_disjoint_iff.mp (hits p hp)
      refine not_disjoint_iff.mpr ⟨i,(swap_mem ..).mpr ?_,ip⟩
      by_cases e : i = y
      · subst i; rwa [Equiv.swap_apply_right]
      have ix : i ≠ x := by rintro rfl; exact safe p hp ip
      rwa [Equiv.swap_apply_of_ne_of_ne ix e]
    · rw [← stable,permute,permute,← map_sdiff,card_map]
      exact w
  · rintro A B ⟨f,_⟩ ⟨g,_⟩ da z bz az
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp f
    have bu := ((family_iff ..).mp g).1
    have ax := da xd
    refine ⟨(family_iff ..).mpr ⟨insert_subset (bu bz) ((erase_subset ..).trans au),?_,?_⟩,?_⟩
    · have miss : z ∉ A.erase x := fun m => az (mem_erase.mp m).2
      rw [card_insert_of_notMem miss,card_erase_of_mem ax]
      have := card_pos.mpr ⟨x,ax⟩
      omega
    · intro p hp
      obtain ⟨i,ia,ip⟩ := not_disjoint_iff.mp (hits p hp)
      have ix : i ≠ x := by rintro rfl; exact safe p hp ip
      exact not_disjoint_iff.mpr ⟨i,mem_insert_of_mem (mem_erase.mpr ⟨ix,ia⟩),ip⟩
    · have one : D \ insert z (A.erase x) ⊆ {x} := by
        intro i hi
        obtain ⟨id,im⟩ := mem_sdiff.mp hi
        apply mem_singleton.mpr
        by_contra ne
        exact im (mem_insert_of_mem (mem_erase.mpr ⟨ne,da id⟩))
      exact (card_le_card one).trans (by rw [card_singleton]; omega)

theorem guard_step (du : D ⊆ U) (xd : x ∈ D) (pos : 0 < b)
    (safe : ∀ p ∈ ps, x ∉ p) (hd : 0 < d) (s : Strategy n)
    (ok : ∀ A, guarded U D d b ps A → s.result A = A) :
    ∃ t : Strategy n, t.height ≤ s.height - 1 ∧
      ∀ A, guarded (U.erase x) (D.erase x) (d-1) b ps A → t.result A = A := by
  obtain ⟨t,low,good⟩ := pivot_save s _ (guard_flex du xd pos safe) ok
  refine ⟨fixOne x t,(fixOne_height ..).trans low,?_⟩
  rintro A ⟨h,w⟩
  obtain ⟨au,ac,hits⟩ := (family_iff ..).mp h
  have ax : x ∉ A := fun m => (mem_erase.mp (au m)).1 rfl
  have f : guarded U D d b ps (insert x A) := by
    refine ⟨(family_iff ..).mpr ⟨insert_subset (du xd) (au.trans (erase_subset ..)),
      by rw [card_insert_of_notMem ax]; omega,?_⟩,?_⟩
    · exact fun p hp u => hits p hp (Disjoint.mono_left (subset_insert ..) u)
    · rwa [show D \ insert x A = D.erase x \ A by ext i; simp; tauto]
  rw [fixOne_spec,good _ f (mem_insert_self ..),erase_insert ax]

theorem guard_many (P : Items n) (du : D ⊆ U) (pd : P ⊆ D) (pos : 0 < b)
    (sz : D.card ≤ P.card + b) (hd : P.card ≤ d)
    (safe : ∀ p ∈ ps, Disjoint P p)
    (s : Strategy n) (ok : ∀ A, guarded U D d b ps A → s.result A = A) :
    feasible (U \ P) (d-P.card) (s.height-P.card) ps := by
  induction P using Finset.induction_on generalizing U D d s with
  | empty =>
    simp only [sdiff_empty,card_empty,Nat.sub_zero,zero_add] at *
    exact ⟨s,le_rfl,fun A m => ok A ⟨m,(card_le_card sdiff_subset).trans sz⟩⟩
  | @insert x P fresh ih =>
    obtain ⟨xd,pd⟩ := insert_subset_iff.mp pd
    rw [card_insert_of_notMem fresh] at sz hd ⊢
    obtain ⟨t,low,good⟩ := guard_step du xd pos
      (fun p hp => disjoint_left.mp (safe p hp) (mem_insert_self ..)) (by omega) s ok
    have sub : P ⊆ D.erase x := fun i m => mem_erase.mpr ⟨by rintro rfl; contradiction,pd m⟩
    have ds : (D.erase x).card ≤ P.card + b := by rw [card_erase_of_mem xd]; omega
    obtain ⟨r,ht,hr⟩ := ih (erase_subset_erase x du) sub ds (by omega)
      (fun p hp => Disjoint.mono_left (subset_insert ..) (safe p hp)) t good
    rw [show U \ insert x P = U.erase x \ P by ext i; simp; tauto,
      show d-(P.card+1) = d-1-P.card by omega]
    exact ⟨r,by omega,hr⟩

end GroupCutoff.Strategy.Global
