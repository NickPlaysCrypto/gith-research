import Mathlib

namespace Convergence

/-- A payment may be split. Every deficit must be met, and the whole column
    charged to a source must fit within that source's available surplus. -/
theorem allocation {I J : Type} (s : Finset I) (t : Finset J)
    (loss : I → ℤ) (gain : J → ℤ) (pay : I → J → ℤ)
    (covered : ∀ i ∈ s, loss i ≤ ∑ j ∈ t, pay i j)
    (capacity : ∀ j ∈ t, ∑ i ∈ s, pay i j ≤ gain j) :
    ∑ i ∈ s, loss i ≤ ∑ j ∈ t, gain j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, pay i j := Finset.sum_le_sum covered
    _ = ∑ j ∈ t, ∑ i ∈ s, pay i j := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum capacity

/-- The target supplies the disjoint decomposition of its growth margin. -/
theorem growth {I J : Type} (s : Finset I) (t : Finset J)
    (loss : I → ℤ) (gain : J → ℤ) (pay : I → J → ℤ)
    (covered : ∀ i ∈ s, loss i ≤ ∑ j ∈ t, pay i j)
    (capacity : ∀ j ∈ t, ∑ i ∈ s, pay i j ≤ gain j)
    (old new factor unused : ℤ) (nonneg : 0 ≤ unused)
    (balance : new - factor * old =
      unused + (∑ j ∈ t, gain j) - ∑ i ∈ s, loss i) :
    factor * old ≤ new := by
  have h := allocation s t loss gain pay covered capacity
  omega

/-- Checking two charges one at a time can spend the same surplus twice. -/
theorem doubleSpend : (2 : ℤ) ≤ 3 ∧ (2 : ℤ) ≤ 3 ∧ ¬ ((2 : ℤ) + 2 ≤ 3) := by
  decide

end Convergence
