import Crossing
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 1800000
variable {n : ℕ} {s : State n} {A E F q : Items n} {tree : Strategy n} {T H : Blocks n}

/-- All actual positive query supports, including singletons. -/
def positive (A : Items n) : Strategy n → Blocks n
  | leaf _ => ∅
  | test q l r => if Disjoint A q then positive A l else insert q (positive A r)

/-- A configuration of two or three positive tests. This check does not
even need to know which of the positive tests came first. -/
def Pattern (H : Blocks n) : Prop :=
  ∃ E ∈ H, ∃ q ∈ H, Interaction H E q

theorem monotone {K : Blocks n} (sub : H ⊆ K) (m : Interaction H E q) : Interaction K E q := by
  rcases m with w|⟨F,f,a,b⟩
  · exact .inl w
  exact .inr ⟨F,sub f,a,b⟩

theorem pattern_of_trace {k : ℕ} (tr : Trace A T tree k) (pos : 0 < k)
    (sub : T ⊆ H) (inc : positive A tree ⊆ H) : Pattern H := by
  induction tr with
  | leaf => omega
  | no h m _ ih =>
    rw [positive,if_pos h] at inc
    cases m with
    | skip => exact ih pos sub inc
  | @yes T U q l r j k h m _ ih =>
    rw [positive,if_neg h] at inc
    have rest := (subset_insert _ _).trans inc
    cases m with
    | skip => exact ih pos sub rest
    | save wide => exact ih pos (insert_subset (inc (mem_insert_self ..)) sub) rest
    | use E mem fits =>
      exact ⟨E,sub mem,q,inc (mem_insert_self ..),monotone sub fits⟩

theorem necessary (d : ℕ) (hn : d < n) (h : n ≤ 3*d) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A) (short : tree.height < n-1) :
    ∃ A, A.card = d ∧ Pattern (positive A tree) := by
  obtain ⟨A,c,k,tr,pos,_⟩ := crossingNeeded d hn h tree correct short
  exact ⟨A,c,pattern_of_trace tr pos (empty_subset _) Subset.rfl⟩

theorem noPattern (d : ℕ) (hn : d < n) (h : n ≤ 3*d) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A)
    (clean : ∀ A, A.card = d → ¬ Pattern (positive A tree)) :
    n-1 ≤ tree.height := by
  by_contra! lt
  obtain ⟨A,c,p⟩ := necessary d hn h tree correct lt
  exact clean A c p

def Laminar (H : Blocks n) := ∀ E ∈ H, ∀ q ∈ H, Disjoint E q ∨ E ⊆ q ∨ q ⊆ E

theorem laminar_clean (lam : Laminar H) : ¬ Pattern H := by
  rintro ⟨E,e,q,t,⟨⟨hit,large⟩,big⟩|⟨F,_,⟨hit,large⟩,other,_⟩⟩
  · rcases lam E e q t with dis|le|ge
    · exact hit dis
    · rw [sdiff_eq_empty_iff_subset.mpr le,card_empty] at large;omega
    · rw [sdiff_eq_empty_iff_subset.mpr ge,card_empty] at big;omega
  · rcases lam E e q t with dis|le|ge
    · exact hit (Disjoint.mono_left sdiff_subset dis)
    · rw [sdiff_eq_empty_iff_subset.mpr (sdiff_subset.trans le),card_empty] at large;omega
    obtain ⟨x,xm,xq⟩ := not_disjoint_iff.mp other
    exact (mem_sdiff.mp xm).2 (ge xq)

theorem laminarBound (d : ℕ) (hn : d < n) (h : n ≤ 3*d) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A)
    (lam : ∀ A, A.card = d → Laminar (positive A tree)) : n-1 ≤ tree.height :=
  noPattern d hn h tree correct fun A c => laminar_clean (lam A c)

/-- Leu's alternative boundary. -/
theorem plusTwo (d : ℕ) (tree : Strategy (3*d+2))
    (correct : ∀ A, A.card = d → tree.result A = A) (short : tree.height < 3*d) :
    ∃ A, A.card = d ∧ Pattern (positive A tree) := by
  obtain ⟨A,c,k,tr,b⟩ := pathBound d (by omega) tree correct
  have := depth_le A tree
  have sz : W d (3*d+2-d) = 3*d+1 := by unfold W;split_ifs <;> omega
  exact ⟨A,c,pattern_of_trace tr (by omega) (empty_subset _) Subset.rfl⟩

end GroupCutoff.Strategy.Reserve
