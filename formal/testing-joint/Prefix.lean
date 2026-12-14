import Scan
open Finset
namespace GroupCutoff.Strategy.Profile
variable {n d : ℕ} {U : Items n} {ps : List (Items n)}

/-- Only the questions on the specified all-positive path are prescribed. -/
def upRun : List (Items n) → Strategy n → Prop
  | [], _ => True
  | _::_, .leaf _ => False
  | p::rest, .test q _ yes => p = q ∧ upRun rest yes

theorem take_run (s : Strategy n) (as : List (Items n))
    (run : upRun ps s) (ok : Global.solves s (family U d as)) :
    ∃ t : Strategy n, t.height + ps.length ≤ s.height ∧
      Global.solves t (family U d (ps.reverse ++ as)) := by
  induction ps generalizing as s with
  | nil => exact ⟨s,by simp,by simpa⟩
  | cons p ps ih =>
    cases s with
    | leaf => contradiction
    | test q no yes =>
      obtain ⟨rfl,next⟩ := (show p = q ∧ upRun ps yes from run)
      obtain ⟨t,ht,good⟩ := ih yes (p::as) next (Global.children ok).2
      refine ⟨t,?_,by simpa using good⟩
      rw [Strategy.height,List.length_cons]
      omega

/-- No condition on the other answers or the finishing strategy.
A free positive B, then a negative triple N and d-2 further positive
triples along this route already force at least 3d-1 paid tests. -/
theorem scan_height {d : ℕ} (low : 2 ≤ d) (high : d ≤ 7)
    {B N : Items (3*d+2)} {pools : List (Items (3*d+2))}
    (sep : (N::B::pools).Pairwise Disjoint)
    (sizes : ∀ p ∈ N::B::pools, p.card = 3)
    (len : pools.length = d-2) (l r : Strategy (3*d+2))
    (run : upRun pools l)
    (ok : Global.solves (test N l r) (family univ d [B])) :
    3*d-1 ≤ (test N l r).height := by
  have left := (Global.children ok).1
  rw [absent] at left
  obtain ⟨t,ht,can⟩ := take_run l [B] run left
  rw [← List.reverse_cons] at can
  obtain ⟨off,tail⟩ := List.pairwise_cons.mp sep
  have dis : (B::pools).reverse.Pairwise Disjoint :=
    List.pairwise_reverse.mpr (tail.imp fun h => Disjoint.symm h)
  have width : ∀ p ∈ (B::pools).reverse, ((univ \ N) ∩ p).card = 3 := by
    intro p hp
    have m := List.mem_reverse.mp hp
    have eq : (univ \ N) ∩ p = p := by
      apply inter_eq_right.mpr
      exact subset_sdiff.mpr ⟨subset_univ _,(off p m).symm⟩
    rw [eq,sizes p (List.mem_cons_of_mem _ m)]
  have room : 3*(d-1)+2 ≤ (univ \ N).card := by
    rw [card_sdiff_of_subset (subset_univ _),sizes N (by simp),card_univ,Fintype.card_fin]
    omega
  have count : (B::pools).reverse.length = d-1 := by
    rw [List.length_reverse,List.length_cons,len]
    omega
  have bound : 2*d-1 < t.height :=
    lt_of_not_ge fun b => scan_obstruction low high dis count width room ⟨t,b,can⟩
  rw [Strategy.height]
  omega
end GroupCutoff.Strategy.Profile
