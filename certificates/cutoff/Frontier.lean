import Individual
open Cut
namespace GroupCutoff.Strategy
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def gaps : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def boundary (d : ℕ) := edge d - gaps.getD (d-1) 0
def best (d : ℕ) := min (d-1) ((4*d-boundary d)/3+1)
def pass (d : ℕ) := decide (d ≤ boundary d ∧ best d < d ∧
    2^(boundary d) < 4 * fastW d (boundary d) (best d))

theorem finite_test : ((List.range 590).all fun i => pass (i+1)) = true := by
  decide +kernel

theorem covered (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 10*n ≤ 27*d)
    (c : d ≥ 591 ∨ n ≤ boundary d) : Exact d n := by
  by_cases big : 591 ≤ d
  · exact large_exact _ _ big hn hr
  have h₁ := List.all_eq_true.mp finite_test (d-1) (List.mem_range.mpr (by omega))
  change pass (d-1+1) = true at h₁
  rw [Nat.sub_add_cancel hd] at h₁
  unfold pass at h₁
  obtain ⟨le,hq,w⟩ := of_decide_eq_true h₁
  rw [← fast d (boundary d) (best d) le] at w
  exact optimal (forbid hn (descend ⟨_,hq,w⟩ n hn (by omega)))

def missing : List (ℕ × ℕ) := (List.range 590).flatMap fun i =>
  (List.range (edge (i+1) - boundary (i+1))).map fun j => (i+1,boundary (i+1)+1+j)

theorem remaining_count : missing.length = 989 := by decide +kernel

theorem total_count : ((List.range 590).map fun i => edge (i+1) - (i+1)).sum = 296121 := by
  decide +kernel

theorem cutoff_except (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 10*n ≤ 27*d)
    (outside : (d,n) ∉ missing) : Exact d n := by
  apply covered _ _ hd hn hr
  by_contra! bad
  apply outside
  apply List.mem_flatMap.mpr
  refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hd]
  have : n ≤ edge d := by unfold edge; omega
  apply List.mem_map.mpr
  exact ⟨n-boundary d-1,List.mem_range.mpr (by omega),Prod.ext rfl (by dsimp; omega)⟩

#print axioms cutoff_except
end GroupCutoff.Strategy
