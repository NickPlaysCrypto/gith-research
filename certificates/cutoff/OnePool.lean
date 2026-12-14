import Counts
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}
def Can (d m p h : ℕ) := ∃ n, ∃ U P : Items n, P ⊆ U ∧ U.card = m ∧ P.card = p ∧ feasible U d h [P]

theorem pool_full {d m h : ℕ} (a : Can d m m h) (hd : 0 < d) : Fits d m h := by
  obtain ⟨n,U,P,pu,um,pm,s,k,ok⟩ := a
  have eq := eq_of_subset_of_card_le pu (by omega)
  subst P
  refine ⟨n,U,s,um,k,?_⟩
  intro A au ac
  apply ok
  obtain ⟨x,ax⟩ := card_pos.mp (ac.symm ▸ hd : 0 < A.card)
  refine (family_iff ..).mpr ⟨au,ac,?_⟩
  simp only [List.mem_singleton]
  intro p ep
  subst p
  exact fun t => disjoint_left.mp t ax (au ax)

theorem full_pool {d m h : ℕ} (a : Fits d m h) : Can d m m h := by
  obtain ⟨n,U,s,um,k,ok⟩ := a
  refine ⟨n,U,U,Subset.rfl,um,um,s,k,?_⟩
  intro A mem
  obtain ⟨au,ac,_⟩ := (family_iff ..).mp mem
  exact ok A au ac

def size (d m p : ℕ) := m.choose d - (m-p).choose d

theorem size_eq {U P : Items n} (d : ℕ) (pu : P ⊆ U) :
    (family U d [P]).card = size d U.card P.card := by
  rw [count_hit,family,family,card_powersetCard,card_powersetCard,card_sdiff_of_subset pu]
  rfl

theorem size_bound {d m p h : ℕ} (t : Can d m p h) : size d m p ≤ 2^h := by
  obtain ⟨n,U,P,pu,rfl,rfl,x⟩ := t
  rw [← size_eq d pu]
  exact capacity_history x

theorem restrict_pool {U P : Items n} (ps : List (Items n)) (d : ℕ) :
    family U d (P::ps) = family U d ((P ∩ U)::ps) := by
  ext A
  simp only [family_iff,List.forall_mem_cons]
  by_cases sub : A ⊆ U
  · have e : Disjoint A (P ∩ U) ↔ Disjoint A P := by
      rw [disjoint_left,disjoint_left]
      exact ⟨fun h _ ha hp => h ha (mem_inter.mpr ⟨hp,sub ha⟩),
        fun h _ ha hp => h ha (mem_inter.mp hp).1⟩
    rw [e]
  · simp [sub]

theorem split_pool {U P : Items n} {d h : ℕ} (f : feasible U d (h+1) [P]) :
    ∃ Q : Items n, Q ⊆ U ∧ feasible (U \ Q) d h [P] ∧ feasible U d h [Q,P] := by
  obtain ⟨q,⟨s,ks,ok⟩,t,kt,res⟩ := branch_history f
  refine ⟨q ∩ U,inter_subset_right,⟨s,ks,?_⟩,t,kt,?_⟩
  · have eq : U \ (q ∩ U) = U \ q := by ext; simp
    rw [eq]
    exact ok
  · rw [← restrict_pool]
    exact res

theorem pool_avoid {U P Q : Items n} {d h : ℕ} (pu : P ⊆ U)
    (f : feasible (U \ Q) d h [P]) :
    Can d (U \ Q).card (P \ Q).card h := by
  obtain ⟨s,k,ok⟩ := f
  have sub : P \ Q ⊆ U \ Q := sdiff_subset_sdiff pu Subset.rfl
  refine ⟨n,U \ Q,P \ Q,sub,rfl,rfl,s,k,?_⟩
  have e : P ∩ (U \ Q) = P \ Q := by
    ext z
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,pu a.1,a.2⟩⟩
  rw [restrict_pool,e] at ok
  exact ok

theorem hit_bound {U P Q : Items n} {d h : ℕ} (pu : P ⊆ U) (f : feasible U d h [Q,P]) :
    size d U.card P.card - size d (U \ Q).card (P \ Q).card ≤ 2^h := by
  have b := capacity_history f
  rw [count_hit, size_eq d pu, restrict_pool] at b
  have e : P ∩ (U \ Q) = P \ Q := by
    ext z
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,pu a.1,a.2⟩⟩
  rw [e, size_eq d (sdiff_subset_sdiff pu (Subset.rfl : Q ⊆ Q))] at b
  exact b

theorem hit_full {U P Q : Items n} {d h : ℕ} (pu : P ⊆ U) (qu : Q ⊆ U)
    (f : feasible U d h [Q,P]) (eq : P.card = U.card) : Can d U.card Q.card h := by
  have e := eq_of_subset_of_card_le pu eq.ge
  subst P
  obtain ⟨s,k,ok⟩ := f
  refine ⟨n,U,Q,qu,rfl,rfl,s,k,?_⟩
  intro A mem
  apply ok
  obtain ⟨sub,ac,hit⟩ := (family_iff ..).mp mem
  have q := hit Q (by simp)
  have u : ¬ Disjoint A U := fun bad => q (Disjoint.mono_right qu bad)
  simp [family_iff,sub,ac,q,u]
end GroupCutoff.Strategy
