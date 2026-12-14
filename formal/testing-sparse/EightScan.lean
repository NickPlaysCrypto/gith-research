import Bridge
open Finset
namespace GroupCutoff.Strategy.Sparse

/-- One supplied positive triple. Along the route with two consecutive
negative answers and then five positive answers, all eight pools are
disjoint triples. Other branches and the continuation are unrestricted. -/
theorem two_negative (core : Bad ⟨20,8,15,sets 6⟩)
    {B N M : Items 26} {ps : List (Items 26)}
    (sep : (N::M::B::ps).Pairwise Disjoint)
    (sizes : ∀ p ∈ N::M::B::ps, p.card = 3)
    (len : ps.length = 5) (l r s : Strategy 26)
    (run : Profile.upRun ps l)
    (ok : Global.solves (test N (test M l r) s) (family univ 8 [B])) :
    23 ≤ (test N (test M l r) s).height := by
  have a := (Global.children ok).1
  rw [absent] at a
  have b := (Global.children a).1
  rw [absent] at b
  obtain ⟨t,ht,good⟩ := Profile.take_run l [B] run b
  rw [← List.reverse_cons] at good
  obtain ⟨outN,tail⟩ := List.pairwise_cons.mp sep
  obtain ⟨outM,rest⟩ := List.pairwise_cons.mp tail
  have dis : (B::ps).reverse.Pairwise Disjoint :=
    List.pairwise_reverse.mpr (rest.imp fun h => Disjoint.symm h)
  have width : ∀ p ∈ (B::ps).reverse, (((univ \ N) \ M) ∩ p).card = 3 := by
    intro p hp
    have m := List.mem_reverse.mp hp
    have m' := List.mem_cons_of_mem M m
    have eq : ((univ \ N) \ M) ∩ p = p := inter_eq_right.mpr (subset_sdiff.mpr
      ⟨subset_sdiff.mpr ⟨subset_univ _,(outN p m').symm⟩,(outM p m).symm⟩)
    rw [eq,sizes p (List.mem_cons_of_mem _ m')]
  have room : 20 ≤ ((univ \ N) \ M).card := by
    have inc : M ⊆ univ \ N := subset_sdiff.mpr
      ⟨subset_univ _,(outN M (List.mem_cons_self ..)).symm⟩
    rw [card_sdiff_of_subset inc,card_sdiff_of_subset (subset_univ _),
      sizes N (by simp),sizes M (by simp),card_univ,Fintype.card_fin]
  have count : (B::ps).reverse.length = 6 := by simp [len]
  have bound : 15 < t.height :=
    lt_of_not_ge fun k => from_layout core dis count width room ⟨t,k,good⟩
  rw [height,height]
  omega
end GroupCutoff.Strategy.Sparse
