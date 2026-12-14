import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Removing one signed point from a truncated real moment sequence

Use a polynomial square vanishing at the proposed point. The unknown mass drops
out, leaving the moments of a positive weight. Testing a second polynomial
square gives inequalities that depend only on the measured moments and the
proposed location. An interval restriction on the positive measure adds the
localizing factors x, R − x and x(R − x).
-/

namespace H1Methods.InverseSpectral.Atom

open MeasureTheory

/-- A positive measure with one subtracted point mass through degree d.
The cancellation works for either sign of c, including c = 0. -/
def Represents (m : ℕ → ℝ) (μ : Measure ℝ) (b c : ℝ) (d : ℕ) : Prop :=
  ∀ n ≤ d, Integrable (fun x : ℝ => x ^ n) μ ∧
    m n = (∫ x : ℝ, x ^ n ∂μ) - c * b ^ n

/-- Multiplication by (X − b)² in the moment functional. -/
def eliminate (m : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  m (n + 2) - 2 * b * m (n + 1) + b ^ 2 * m n

/-- A weighted moment representation with explicit integrability for each required degree. -/
def Weighted (m : ℕ → ℝ) (μ : Measure ℝ) (w : ℝ → ℝ) (d : ℕ) : Prop :=
  ∀ n ≤ d, Integrable (fun x => w x * x ^ n) μ ∧
    (∫ x, w x * x ^ n ∂μ) = m n

variable {m : ℕ → ℝ} {μ : Measure ℝ} {b c R : ℝ} {d : ℕ} {w : ℝ → ℝ}

/-- The transformed moments depend on the positive part and the location alone. -/
theorem eliminate_weighted (h : Represents m μ b c (d + 2)) :
    Weighted (eliminate m b) μ (fun x => (x - b) ^ 2) d := by
  intro n hn
  obtain ⟨h₀, e₀⟩ := h n (hn.trans (Nat.le_add_right d 2))
  obtain ⟨h₁, e₁⟩ := h (n + 1) (Nat.le.step (Nat.add_le_add_right hn 1))
  obtain ⟨h₂, e₂⟩ := h (n + 2) (Nat.add_le_add_right hn 2)
  have eq : (fun x : ℝ => (x - b) ^ 2 * x ^ n) =
      fun x => x ^ (n + 2) - 2 * b * x ^ (n + 1) + b ^ 2 * x ^ n := by
    funext x
    rw [pow_add, pow_succ]
    ring
  rw [eq]
  have hs : Integrable (fun x : ℝ => x ^ (n + 2) - 2 * b * x ^ (n + 1)) μ :=
    h₂.sub (h₁.const_mul (2 * b))
  refine ⟨hs.add (h₀.const_mul (b ^ 2)), ?_⟩
  rw [integral_add hs (h₀.const_mul (b ^ 2)),
      integral_sub h₂ (h₁.const_mul (2 * b)), integral_const_mul, integral_const_mul,
      eliminate, e₀, e₁, e₂, pow_add b n 2, pow_succ b n]
  ring

/-- Multiplication by an affine function costs one more measured moment. -/
theorem affine_weighted (h : Weighted m μ w (d + 1)) (a t : ℝ) :
    Weighted (fun n => a * m n + t * m (n + 1)) μ (fun x => (a + t * x) * w x) d := by
  intro n hn
  obtain ⟨h₀, e₀⟩ := h n (Nat.le.step hn)
  obtain ⟨h₁, e₁⟩ := h (n + 1) (Nat.add_le_add_right hn 1)
  have eq : (fun x : ℝ => (a + t * x) * w x * x ^ n) =
      fun x => a * (w x * x ^ n) + t * (w x * x ^ (n + 1)) := by
    funext x
    rw [pow_succ]
    ring
  rw [eq]
  refine ⟨(h₀.const_mul a).add (h₁.const_mul t), ?_⟩
  rw [integral_add (h₀.const_mul a) (h₁.const_mul t), integral_const_mul,
      integral_const_mul, e₀, e₁]

/-- Every finitely supported polynomial square is a valid test of a nonnegative weight. -/
theorem weighted_hankel (h : Weighted m μ w d) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (s : Finset ℕ) (p : ℕ → ℝ) (hd : ∀ i ∈ s, ∀ j ∈ s, i + j ≤ d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * m (i + j) := by
  let f (i j : ℕ) (x : ℝ) := p i * p j * (w x * x ^ (i + j))
  have hi (i) (h₁ : i ∈ s) (j) (h₂ : j ∈ s) : Integrable (f i j) μ :=
    (h _ (hd i h₁ j h₂)).1.const_mul _
  have hn : 0 ≤ ∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x ∂μ := by
    apply integral_nonneg_of_ae
    refine hw.mono fun x hx => ?_
    have he : w x * (∑ i ∈ s, p i * x ^ i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i j x := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [pow_add]
      ring
    change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j x
    rw [← he]
    exact mul_nonneg hx (sq_nonneg _)
  rw [integral_finsetSum s (fun i h₁ => integrable_finsetSum s (hi i h₁))] at hn
  refine hn.trans_eq (Finset.sum_congr rfl fun i h₁ => ?_)
  rw [integral_finsetSum s (hi i h₁)]
  refine Finset.sum_congr rfl fun j h₂ => ?_
  unfold f
  rw [integral_const_mul, (h _ (hd i h₁ j h₂)).2]

/-- No support assumption is needed for the basic Hankel test. -/
theorem hankel_nonneg (h : Represents m μ b c (d + 2))
    (s : Finset ℕ) (p : ℕ → ℝ) (hd : ∀ i ∈ s, ∀ j ∈ s, i + j ≤ d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * eliminate m b (i + j) :=
  weighted_hankel (eliminate_weighted h) (ae_of_all μ fun _ => sq_nonneg _) s p hd

/-- The affine factors X and R − X bound the next unknown moment from opposite sides. -/
theorem affine_nonneg (h : Represents m μ b c (d + 3)) (a t : ℝ)
    (hs : ∀ᵐ x ∂μ, 0 ≤ a + t * x)
    (s : Finset ℕ) (p : ℕ → ℝ) (hd : ∀ i ∈ s, ∀ j ∈ s, i + j ≤ d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j *
      (a * eliminate m b (i + j) + t * eliminate m b (i + j + 1)) := by
  apply weighted_hankel (affine_weighted (eliminate_weighted h) a t) _ s p hd
  exact hs.mono fun _ hx => mul_nonneg hx (sq_nonneg _)

/-- The factor X(R − X) gives a support-sensitive test using four extra moments. -/
theorem localized_nonneg (h : Represents m μ b c (d + 4))
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) R)
    (s : Finset ℕ) (p : ℕ → ℝ) (hd : ∀ i ∈ s, ∀ j ∈ s, i + j ≤ d) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j *
      (R * eliminate m b (i + j + 1) - eliminate m b (i + j + 2)) := by
  have h₁ := affine_weighted (d := d + 1) (eliminate_weighted h) 0 1
  have h₂ := affine_weighted (d := d) h₁ R (-1)
  have hn : ∀ᵐ x ∂μ, 0 ≤ (R + -1 * x) * ((0 + 1 * x) * (x - b) ^ 2) := by
    refine hs.mono fun x hx => ?_
    simp only [zero_add, one_mul, neg_mul, ← sub_eq_add_neg]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hx.1 (sq_nonneg _))
  simpa only [zero_mul, zero_add, one_mul, neg_mul, ← sub_eq_add_neg] using
    weighted_hankel h₂ hn s p hd

/-- A negative localized test certifies strictly positive mass above the candidate endpoint. -/
theorem mass_above (h : Represents m μ b c (d + 4)) (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (s : Finset ℕ) (p : ℕ → ℝ) (hd : ∀ i ∈ s, ∀ j ∈ s, i + j ≤ d)
    (hneg : (∑ i ∈ s, ∑ j ∈ s, p i * p j *
      (R * eliminate m b (i + j + 1) - eliminate m b (i + j + 2))) < 0) :
    0 < μ (Set.Ioi R) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hh : ∀ᵐ x ∂μ, x ≤ R := by
    rw [ae_iff]
    simpa only [not_le, Set.Ioi] using hz
  exact hneg.not_ge (localized_nonneg h (hs.and hh) s p hd)

end H1Methods.InverseSpectral.Atom
