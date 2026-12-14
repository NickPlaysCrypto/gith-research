import DimerBounds.Planes
import DimerBounds.Product
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
Classical inputs are explicit propositions, never added as axioms.
Stanley, On dimer coverings of rectangles of fixed width (1985), formula (2).
Guo and Tao, arXiv:2605.28195, proof of Theorem 6 (Lagarias).
-/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
open Real

def angle (w : ℕ) (i : Fin (w/2)) : ℝ := (i.val + 1 : ℝ) * π / (w+1 : ℝ)
def cosine (w : ℕ) (i : Fin (w/2)) := cos (angle w i)
def radical (w : ℕ) (i : Fin (w/2)) := √(1 + (cosine w i)^2)
def unitRoot (w : ℕ) (i : Fin (w/2)) := cosine w i + radical w i

lemma angle_mem (w : ℕ) (i : Fin (w/2)) : angle w i ∈ Set.Ioo 0 (π/2) := by
  constructor
  · unfold angle
    positivity
  unfold angle
  have lt : 2 * (i.val + 1 : ℝ) < (w : ℝ)+1 := by
    exact_mod_cast (show 2 * (i.val + 1) < w+1 by have := i.isLt; omega)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right lt pi_pos]

lemma cosine_pos (w : ℕ) (i : Fin (w/2)) : 0 < cosine w i :=
  cos_pos_of_mem_Ioo ⟨lt_trans (by linarith [pi_pos]) (angle_mem w i).1, (angle_mem w i).2⟩

lemma root_gt (w : ℕ) (i : Fin (w/2)) : 1 < unitRoot w i := by
  have h : 1 ≤ radical w i := by
    have e := sqrt_le_sqrt (show 1 ≤ 1 + (cosine w i)^2 by linarith [sq_nonneg (cosine w i)])
    rwa [sqrt_one] at e
  unfold unitRoot
  linarith [cosine_pos w i]

lemma root_injective (w : ℕ) : Function.Injective (unitRoot w) := by
  suffices anti : StrictAnti (unitRoot w) from anti.injective
  intro i j h
  have ha : angle w i < angle w j := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from h)) _) pi_pos) (by positivity)
  have hc : cosine w j < cosine w i := cos_lt_cos_of_nonneg_of_le_pi (angle_mem w i).1.le
    (by linarith [(angle_mem w j).2, pi_pos]) ha
  have hs : radical w j ≤ radical w i := sqrt_le_sqrt
    (by nlinarith [cosine_pos w j] : 1 + (cosine w j)^2 ≤ 1 + (cosine w i)^2)
  exact add_lt_add_of_lt_of_le hc hs

lemma flip_root (w : ℕ) (i : Fin (w/2)) :
    cosine w i - radical w i = -(unitRoot w i)⁻¹ := by
  have hn := (zero_lt_one.trans (root_gt w i)).ne'
  have sq : (radical w i)^2 = 1 + (cosine w i)^2 :=
    sq_sqrt (by positivity)
  rw [← neg_one_mul, ← div_eq_mul_inv, eq_div_iff hn, unitRoot]
  nlinarith

/-- External input A, restricted to even lengths of one ordinary planar rectangle. -/
def StanleyEven (w : ℕ) : Prop :=
  ∀ n, planarCount w (2*n) = ∏ i, factor (unitRoot w i) n

/-- External input B. Each radical can be conjugated separately over all cosines.
Only the real embeddings needed in the proof are specified. -/
def RadicalFlips (w : ℕ) : Prop :=
  ∃ (K : Subfield ℝ) (c t : Fin (w/2) → K),
    (∀ j, (c j : ℝ) = cosine w j) ∧ (∀ j, (t j : ℝ) = radical w j) ∧
    ∀ i, ∃ f : K →+* ℝ, (∀ j, f (c j) = cosine w j) ∧
      f (t i) = -radical w i ∧ ∀ j, j ≠ i → f (t j) = radical w j

theorem separate_of_flips {w : ℕ} (h : RadicalFlips w) :
    SeparateInversions (fourth (unitRoot w)) := by
  obtain ⟨K, c, t, hc, ht, hf⟩ := h
  refine ⟨K, fun j => (c j + t j)^4, fun j => ?_, fun i => ?_⟩
  · simp [fourth, unitRoot, hc, ht]
  obtain ⟨f, hfc, hft, other⟩ := hf i
  refine ⟨f, ?_, fun j hj => ?_⟩
  · rw [map_pow, map_add, hfc, hft, ← sub_eq_add_neg, flip_root, fourth]
    rw [← inv_pow]
    ring
  · rw [map_pow, map_add, hfc, other j hj]
    rfl

theorem at_zero {w : ℕ} (h : StanleyEven w) (n : ℕ) :
    partition w 0 (2*n) = (∏ i, factor (unitRoot w i) n)^2 := by
  rw [decouple, h n]

theorem generic_quadratic {w : ℕ} (h : StanleyEven w) :
    GenericBound w (w/2 * (w/2 + 1) + 1) :=
  quadratic_of_product _ (root_gt w) (root_injective w) (at_zero h)

theorem generic_exponential {w : ℕ} (h : StanleyEven w) (g : RadicalFlips w) :
    GenericBound w (3^(w/2)) :=
  exponential_of_product _ (root_gt w) (separate_of_flips g) (at_zero h)

/-- The precise family-wide arithmetic input used for the prime-width subsequence. -/
def PrimeFlipTheorem : Prop :=
  ∀ w : ℕ, Nat.Prime (w+1) → Odd (w+1) → w+1 ≠ 7 → RadicalFlips w

theorem generic_prime_widths (stanley : ∀ w : ℕ, StanleyEven w)
    (flips : PrimeFlipTheorem) (w : ℕ)
    (hp : Nat.Prime (w+1)) (ho : Odd (w+1)) (h7 : w+1 ≠ 7) :
    GenericBound w (3^(w/2)) :=
  generic_exponential (stanley w) (flips w hp ho h7)

theorem at_transcendental {w s : ℕ} (h : GenericBound w s)
    {a : ℝ} (ha : 0 < a) (ht : Transcendental ℤ a) (r N : ℕ) (c : ℕ → ℝ)
    (recurrence : Recurs (partition w a) r N c) : s ≤ r := by
  obtain ⟨E, _, alg, bound⟩ := h
  exact bound a ha (fun he => ht (alg a he)) r N c recurrence

end DimerStrip
