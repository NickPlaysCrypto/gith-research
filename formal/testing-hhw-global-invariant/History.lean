import Branches
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

/-- U omits every site ruled out by a negative answer. Each pool in ps
must meet the unknown set. -/
def family (U : Items n) (d : ℕ) : List (Items n) → Finset (Items n)
  | [] => U.powersetCard d
  | p::ps => (family U d ps).filter fun A => ¬ Disjoint A p

theorem family_iff (U A : Items n) (d : ℕ) (ps : List (Items n)) :
    A ∈ family U d ps ↔ A ⊆ U ∧ A.card = d ∧ ∀ p ∈ ps, ¬ Disjoint A p := by
  induction ps with
  | nil => simp [family,mem_powersetCard]
  | cons p ps ih =>
    simp only [family,mem_filter,ih,List.forall_mem_cons]
    tauto

theorem absent (U p : Items n) (d : ℕ) (ps : List (Items n)) :
    ((family U d ps).filter fun A => Disjoint A p) = family (U \ p) d ps := by
  ext A
  simp only [mem_filter,family_iff,subset_sdiff]
  tauto

theorem count_hit (U p : Items n) (d : ℕ) (ps : List (Items n)) :
    (family U d (p::ps)).card = (family U d ps).card - (family (U \ p) d ps).card := by
  have t := card_filter_add_card_filter_not (s := family U d ps) (fun A => Disjoint A p)
  rw [absent] at t
  rw [family]
  omega

def feasible (U : Items n) (d h : ℕ) (ps : List (Items n)) :=
  ∃ s : Strategy n, s.height ≤ h ∧ ∀ A ∈ family U d ps, s.result A = A

theorem capacity_history {U : Items n} {d h : ℕ} {ps : List (Items n)}
    (f : feasible U d h ps) : (family U d ps).card ≤ 2^h := by
  obtain ⟨s,k,ok⟩ := f
  exact (family_capacity s _ ok).trans (Nat.pow_le_pow_right (by decide) k)

theorem branch_history {U : Items n} {d h : ℕ} {ps : List (Items n)}
    (f : feasible U d (h+1) ps) :
    ∃ p : Items n, feasible (U \ p) d h ps ∧ feasible U d h (p::ps) := by
  obtain ⟨s,k,ok⟩ := f
  cases s with
  | leaf a =>
    refine ⟨∅,by simpa using (show feasible U d h ps from ⟨leaf a,Nat.zero_le _,ok⟩),
      leaf a,Nat.zero_le _,?_⟩
    intro A mem
    exact ok A (mem_filter.mp mem).1
  | test p l r =>
    simp only [height] at k
    refine ⟨p,⟨l,by omega,?_⟩,r,by omega,?_⟩
    · intro A mem
      rw [← absent] at mem
      obtain ⟨m,dis⟩ := mem_filter.mp mem
      simpa only [result,if_pos dis] using ok A m
    · intro A mem
      obtain ⟨m,dis⟩ := mem_filter.mp mem
      simpa only [result,if_neg dis] using ok A m

theorem history_twins {U : Items n} {x y : Fin n} {ps : List (Items n)} (d : ℕ)
    (xu : x ∈ U) (yu : y ∈ U) (ne : x ≠ y)
    (same : ∀ p ∈ ps, x ∈ p ↔ y ∈ p) :
    Twins (fun A => A ∈ family U d ps) x y := by
  constructor
  · intro A m
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp m
    apply (family_iff ..).mpr
    have stable (q : Items n) (eq : x ∈ q ↔ y ∈ q) : permute (Sw x y) q = q := by
      ext i
      rw [swap_mem,Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all
    refine ⟨?_,by rw [permute,card_map,ac],?_⟩
    · conv => rhs; rw [← stable U (by simp [xu,yu])]
      exact map_subset_map.mpr au
    · intro q hq
      conv => rhs; rw [← stable q (same q hq)]
      exact fun dis => hits q hq ((disjoint_map (Sw x y).toEmbedding).mp dis)
  · intro A B m b ax ay z bz az
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp m
    have bu := ((family_iff ..).mp b).1
    have za : z ∉ A.erase x := fun a => az (mem_erase.mp a).2
    apply (family_iff ..).mpr
    refine ⟨insert_subset (bu bz) ((erase_subset ..).trans au), ?_,?_⟩
    · rw [card_insert_of_notMem za,card_erase_of_mem ax]
      have := card_pos.mpr ⟨x,ax⟩
      omega
    · intro q hq dis
      obtain ⟨i,ia,iq⟩ := not_disjoint_iff.mp (hits q hq)
      by_cases ix : i = x
      · subst i
        exact disjoint_left.mp dis (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,ay⟩)) ((same q hq).mp iq)
      · exact disjoint_left.mp dis (mem_insert_of_mem (mem_erase.mpr ⟨ix,ia⟩)) iq

theorem history_save {U : Items n} {x y : Fin n} {ps : List (Items n)} {d h : ℕ}
    (xu : x ∈ U) (yu : y ∈ U) (ne : x ≠ y) (hd : 0 < d)
    (same : ∀ p ∈ ps, x ∈ p ↔ y ∈ p) (f : feasible U d h ps) :
    feasible (U.erase x) (d-1) (h-1) (ps.filter fun p => x ∉ p) := by
  obtain ⟨s,k,ok⟩ := f
  obtain ⟨t,ht,good⟩ := save s _ x y ne (history_twins d xu yu ne same) ok
  refine ⟨fixOne x t,(fixOne_height ..).trans (by omega),?_⟩
  intro A m
  obtain ⟨au,ac,hits⟩ := (family_iff ..).mp m
  have ax : x ∉ A := fun h => (mem_erase.mp (au h)).1 rfl
  have b : insert x A ∈ family U d ps := by
    apply (family_iff ..).mpr
    refine ⟨insert_subset xu (au.trans (erase_subset ..)),by rw [card_insert_of_notMem ax]; omega,?_⟩
    intro p hp dis
    obtain ⟨xp,dj⟩ := disjoint_insert_left.mp dis
    exact hits p (List.mem_filter.mpr ⟨hp,by simpa using xp⟩) dj
  rw [fixOne_spec,good _ b (mem_insert_self ..),erase_insert ax]

#print axioms count_hit
#print axioms history_save
end GroupCutoff.Strategy
