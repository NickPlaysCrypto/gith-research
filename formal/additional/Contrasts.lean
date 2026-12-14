import Std

/- For each sample the first rate is a/b and the second is c/d.
   An adverse edit subtracts one from a or adds one to c.
   Each theorem certifies a strict gap and exhibits a first tie or reversal. -/
namespace RateChecks

def Sharp (a b c d k : Nat) : Prop :=
  (∀ x y : Nat, x ≤ a → c + y ≤ d → x + y ≤ k → (a - x) * d > (c + y) * b) ∧
  (∃ x y : Nat, x ≤ a ∧ c + y ≤ d ∧ x + y = k + 1 ∧ (a - x) * d ≤ (c + y) * b)

theorem waterCoverage_first : Sharp 2509 3498 2535 3715 122 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨123, 0, by decide⟩
#print axioms waterCoverage_first

theorem waterCoverage_second : Sharp 2667 3715 2324 3569 238 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 239, by decide⟩
#print axioms waterCoverage_second

theorem waterQuality_first : Sharp 3093 3798 1951 3415 830 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 831, by decide⟩
#print axioms waterQuality_first

theorem waterQuality_second : Sharp 2846 3726 2145 3558 572 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 573, by decide⟩
#print axioms waterQuality_second

theorem nitrogen_first : Sharp 6 192 0 78 2 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 3, by decide⟩
#print axioms nitrogen_first

theorem nitrogen_second : Sharp 9 192 0 95 4 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 5, by decide⟩
#print axioms nitrogen_second

theorem oxygen_first : Sharp 34 238 0 32 4 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 5, by decide⟩
#print axioms oxygen_first

theorem oxygen_second : Sharp 44 253 0 34 5 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨0, 6, by decide⟩
#print axioms oxygen_second

theorem routes_first : Sharp 494 1011 482 1011 11 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨12, 0, by decide⟩
#print axioms routes_first

theorem routes_second : Sharp 503 983 444 983 58 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨59, 0, by decide⟩
#print axioms routes_second

theorem radio_first : Sharp 17 461 10 942 12 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨13, 0, by decide⟩
#print axioms radio_first

theorem radio_second : Sharp 23 466 15 898 15 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨16, 0, by decide⟩
#print axioms radio_second

theorem radioHigh_first : Sharp 14 267 7 608 10 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨11, 0, by decide⟩
#print axioms radioHigh_first

theorem radioHigh_second : Sharp 13 270 9 579 8 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨9, 0, by decide⟩
#print axioms radioHigh_second

theorem radioLow_first : Sharp 3 194 3 334 1 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨2, 0, by decide⟩
#print axioms radioLow_first

theorem radioLow_second : Sharp 10 196 6 319 6 := by
  constructor
  · intro x y hx hy h
    omega
  · exact ⟨7, 0, by decide⟩
#print axioms radioLow_second

end RateChecks

/- First-round plurality counts for A, B, C. If C is last its ballots
   transfer to A. If B is last its BCA ballots transfer to C and BAC to A.
   This predicate is specialized to the two tie-free elimination paths. -/
namespace Runoff

def electsA (abc cab bca bac : Nat) : Prop :=
  cab < abc ∧ cab < bca + bac ∧ abc + cab > bca + bac

def electsC (abc cab bca bac : Nat) : Prop :=
  bca + bac < abc ∧ bca + bac < cab ∧ cab + bca > abc + bac

theorem raising_loses : electsA 6 5 4 2 ∧ electsC (6+2) 5 4 (2-2) := by
  unfold electsA electsC
  decide
#print axioms raising_loses
end Runoff
