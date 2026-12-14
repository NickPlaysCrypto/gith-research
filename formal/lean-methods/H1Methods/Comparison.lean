import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite comparison and simultaneous choice (R02, R31). We take the common
measurement and the compatible local laws as *inputs*. No existence theorem
for tensor prices, adelic laws or Hodge filtrations is assumed in the library.
-/
namespace H1Methods.Comparison

variable {ι κ : Type*}

/-- A weighted product-formula lower bound on the measured gaps bounds the
total shortfall. The weights need not sum to one. -/
theorem slack_budget (s : Finset ι) (w observed cost : ι → ℝ) (base rate : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (compatible : 0 ≤ ∑ i ∈ s, w i * (observed i - base))
    (local_gap : ∀ i ∈ s, observed i ≤ base + rate * cost i) :
    (∀ i ∈ s, 0 ≤ w i * (base + rate * cost i - observed i)) ∧
    (∑ i ∈ s, w i * (base + rate * cost i - observed i)) ≤
      rate * ∑ i ∈ s, w i * cost i := by
  refine ⟨fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (local_gap i hi)), ?_⟩
  calc
    _ = rate * (∑ i ∈ s, w i * cost i) - ∑ i ∈ s, w i * (observed i - base) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := sub_le_self _ compatible

/-- A bound on the expectation of a sum of nonnegative losses gives a
single positive-mass sample that works for every test, including zero tests. -/
theorem simultaneous_choice (s : Finset ι) (tests : Finset κ)
    (w : ι → ℝ) (loss : ι → κ → ℝ) (budget : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (hn : ∀ i ∈ s, ∀ j ∈ tests, 0 ≤ loss i j)
    (avg : ∑ i ∈ s, w i * (∑ j ∈ tests, loss i j) ≤ budget) :
    ∃ i ∈ s, 0 < w i ∧ ∀ j ∈ tests, loss i j ≤ budget := by
  have some_pos : ∃ i ∈ s, 0 < w i := by
    by_contra! h
    have h0 := Finset.sum_nonpos h
    linarith
  have hgood : ∃ i ∈ s, 0 < w i ∧ ∑ j ∈ tests, loss i j ≤ budget := by
    by_contra! h
    obtain ⟨i, hi, hp⟩ := some_pos
    have strict : (∑ x ∈ s, w x * budget) < ∑ x ∈ s, w x * (∑ j ∈ tests, loss x j) := by
      apply Finset.sum_lt_sum
      · intro x hx
        rcases (hw x hx).eq_or_lt with he | he
        · simp [← he]
        · exact mul_le_mul_of_nonneg_left (h x hx he).le he.le
      · exact ⟨i, hi, mul_lt_mul_of_pos_left (h i hi hp) hp⟩
    rw [← Finset.sum_mul, mass, one_mul] at strict
    exact (not_lt_of_ge avg) strict
  obtain ⟨i, hi, hp, small⟩ := hgood
  exact ⟨i, hi, hp, fun j hj => (Finset.single_le_sum (hn i hi) hj).trans small⟩

/-- Turn a local comparison into one simultaneous choice. The same weighted
sample space must carry every test. Separate minimizers would not suffice. -/
theorem select_from_slack (s : Finset ι) (tests : Finset κ)
    (w observed cost : ι → ℝ) (loss : ι → κ → ℝ) (base rate : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (compatible : 0 ≤ ∑ i ∈ s, w i * (observed i - base))
    (hn : ∀ i ∈ s, ∀ j ∈ tests, 0 ≤ loss i j)
    (local_bound : ∀ i ∈ s, observed i + (∑ j ∈ tests, loss i j) ≤ base + rate * cost i) :
    ∃ i ∈ s, 0 < w i ∧ ∀ j ∈ tests, loss i j ≤ rate * ∑ x ∈ s, w x * cost x := by
  have local_gap : ∀ i ∈ s, observed i ≤ base + rate * cost i := by
    intro i hi
    exact (le_add_of_nonneg_right (Finset.sum_nonneg (hn i hi))).trans (local_bound i hi)
  apply simultaneous_choice s tests w loss _ hw mass hn
  refine le_trans ?_ (slack_budget s w observed cost base rate hw compatible local_gap).2
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (by linarith [local_bound i hi]) (hw i hi)

/-- Even one surviving direction with positive slope defeats a fixed budget.
The test witnessing the lower bound may vary with the sample and the index. -/
theorem exclude_survivor (s : Finset ι) (tests : Finset κ)
    (w : ι → ℝ) (loss : ℕ → ι → κ → ℝ) (budget slope : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (hn : ∀ n, ∀ i ∈ s, ∀ j ∈ tests, 0 ≤ loss n i j)
    (avg : ∀ n, ∑ i ∈ s, w i * (∑ j ∈ tests, loss n i j) ≤ budget)
    (hs : 0 < slope) :
    ¬ (∀ n : ℕ, ∀ i ∈ s, 0 < w i → ∃ j ∈ tests, n * slope ≤ loss n i j) := by
  intro survives
  obtain ⟨n, h⟩ := exists_nat_gt (budget / slope)
  obtain ⟨i, hi, hpos, small⟩ := simultaneous_choice s tests w (loss n) budget hw mass (hn n) (avg n)
  obtain ⟨j, hj, big⟩ := survives n i hi hpos
  exact (not_lt_of_ge (big.trans (small j hj))) ((div_lt_iff₀ hs).mp h)

end H1Methods.Comparison
