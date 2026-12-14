import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A robust obstruction to positive mixtures of real rates

A polynomial square tests a truncated moment vector without solving for
nodes or diagonalizing a Hankel matrix. The applications take outward
rounded enclosures as hypotheses. Deriving them from a graph is separate.
-/

namespace H1Methods.MomentSquare

open MeasureTheory

def Represents (m : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ μ : Measure ℝ, ∀ k ≤ d, Integrable (fun x : ℝ => x ^ k) μ ∧
    (∫ x : ℝ, x ^ k ∂μ) = m k

theorem hankel {m : ℕ → ℝ} {d : ℕ} (h : Represents m d) (s : Finset ℕ) (c : ℕ → ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i+j ≤ d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * m (i+j) := by
  obtain ⟨μ, hμ⟩ := h
  let f (i j : ℕ) (x : ℝ) := c i * c j * x ^ (i+j)
  have hi (i) (h : i ∈ s) (j) (h' : j ∈ s) : Integrable (f i j) μ :=
    (hμ _ (hd i h j h')).1.const_mul _
  have hn : 0 ≤ ∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * x ^ (i+j)
    have he : (∑ i ∈ s, c i * x ^ i)^2 = ∑ i ∈ s, ∑ j ∈ s, c i * c j * x ^ (i+j) := by
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    exact he ▸ sq_nonneg _
  rw [integral_finsetSum s (fun i h => integrable_finsetSum s (hi i h))] at hn
  refine hn.trans_eq (Finset.sum_congr rfl fun i h => ?_)
  rw [integral_finsetSum s (hi i h)]
  refine Finset.sum_congr rfl fun j h' => ?_
  unfold f
  rw [integral_const_mul, (hμ _ (hd i h j h')).2]

/-- The first nine unscaled jumps at slopes 1/(n+1), with rational endpoints. -/
def Box (m : ℕ → ℝ) : Prop :=
  m 0 ≤ 14172068186 / 10^11 ∧
  14028497284 / 10^12 ≤ m 1 ∧ m 1 ≤ 14028497287 / 10^12 ∧
  14060486921 / 10^13 ≤ m 2 ∧ m 2 ≤ 14060486925 / 10^13 ∧
  14418476163 / 10^14 ≤ m 3 ∧ m 3 ≤ 14418476170 / 10^14 ∧
  15015327212 / 10^15 ≤ m 4 ∧ m 4 ≤ 15015327225 / 10^15 ∧
  15793077876 / 10^16 ≤ m 5 ∧ m 5 ≤ 15793077899 / 10^16 ∧
  m 6 ≤ 16721221919 / 10^17 ∧
  17784539678 / 10^18 ≤ m 7 ∧
  m 8 ≤ 18976491734 / 10^19

/-- Each of the first three starting indices has its own negative square. -/
theorem exclusions {m : ℕ → ℝ} (h : Box m) :
    ¬ Represents m 4 ∧ ¬ Represents (fun i => m (i+1)) 4 ∧
      ¬ Represents (fun i => m (i+2)) 6 := by
  obtain ⟨h0, h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h7, h8⟩ := h
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · have ht := hankel r {0,1,2} (fun i => if i = 0 then 2 else if i = 1 then -29 else 100)
      (by simp)
    norm_num [Finset.sum_insert] at ht
    linarith only [ht, h0, h1, h2', h3, h4']
  · have ht := hankel r {0,1,2} (fun i => if i = 0 then 20 else if i = 1 then -500 else 2900)
      (by simp)
    norm_num [Finset.sum_insert] at ht
    linarith only [ht, h1', h2, h3', h4, h5']
  · have ht := hankel r {0,1,2,3}
      (fun i => if i = 0 then -54 else if i = 1 then 2170 else if i = 2 then -27900 else 115000)
      (by simp)
    norm_num [Finset.sum_insert] at ht
    linarith only [ht, h2', h3, h4', h5, h6, h7, h8]

end H1Methods.MomentSquare
