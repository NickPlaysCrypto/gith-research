import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Signed transfer observations

Moving a mark across a block gives a commutator. The count loss is the
cross product of two successive counts with the initial counts. Both
linear observations of the block vanish on the identity. A quadratic
relation therefore forces their paired observations onto a single line,
even in degenerate cases where a ratio would divide by zero.
-/

namespace H1Methods.SignedTransfer

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def signal (φ : A →ₗ[K] K) (V B : A) (n : ℕ) : K :=
  φ (V ^ n * B - B * V ^ n)

def loss (φ : A →ₗ[K] K) (V : A) (n : ℕ) : K :=
  φ V * φ (V ^ n) - φ 1 * φ (V ^ (n+1))

theorem span_pow {V : A} {c d : K} (h : V ^ 2 = c • V + d • (1 : A)) (n : ℕ) :
    ∃ a b : K, V ^ n = a • V + b • (1 : A) := by
  induction n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, he⟩ := ih
    refine ⟨a*c+b, a*d, ?_⟩
    rw [pow_succ, he, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, h,
      smul_add, smul_smul, smul_smul, add_smul, add_right_comm]

theorem paired (φ : A →ₗ[K] K) {V : A} (B : A) {c d : K}
    (h : V ^ 2 = c • V + d • (1 : A)) (n : ℕ) :
    ∃ a : K, signal φ V B n = a * signal φ V B 1 ∧ loss φ V n = a * loss φ V 1 := by
  obtain ⟨a, b, he⟩ := span_pow h n
  refine ⟨a, ?_, ?_⟩
  · simp only [signal, he, pow_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  · unfold loss
    rw [pow_succ V n, he, pow_succ V 1, pow_one, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

/-- Check one block once, then use the identity at every length without division. -/
theorem propagate (φ : A →ₗ[K] K) {V : A} (B : A) {c d p q : K}
    (h : V ^ 2 = c • V + d • (1 : A))
    (base : p * signal φ V B 1 = q * loss φ V 1) (n : ℕ) :
    p * signal φ V B n = q * loss φ V n := by
  obtain ⟨a, ha, ha'⟩ := paired φ B h n
  rw [ha, ha', mul_left_comm p, base, mul_left_comm q]

theorem quadratic (V : Matrix (Fin 2) (Fin 2) K) :
    V ^ 2 = (V 0 0 + V 1 1) • V + (V 0 1 * V 1 0 - V 0 0 * V 1 1) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable (φ : Matrix (Fin 2) (Fin 2) K →ₗ[K] K) (V B : Matrix (Fin 2) (Fin 2) K)

/-- Any nonzero minor of two observed pairs excludes every two-state representation. -/
theorem two_state_minor (i j : ℕ) :
    signal φ V B i * loss φ V j = signal φ V B j * loss φ V i := by
  obtain ⟨a, ha, ha'⟩ := paired φ B (quadratic V) i
  obtain ⟨b, hb, hb'⟩ := paired φ B (quadratic V) j
  rw [ha, hb, ha', hb']
  ring

theorem two_state_ratio (i j : ℕ) (hi : loss φ V i ≠ 0) (hj : loss φ V j ≠ 0) :
    signal φ V B i / loss φ V i = signal φ V B j / loss φ V j :=
  (div_eq_div_iff hi hj).mpr (two_state_minor φ V B i j)

/-- For a corner observation only four off-diagonal entries matter for the multiplier. -/
theorem corner_law (hφ : ∀ X, φ X = X 0 0) (κ : K)
    (h : V 0 1 * B 1 0 - B 0 1 * V 1 0 = κ * (-(V 0 1 * V 1 0))) (n : ℕ) :
    signal φ V B n = κ * loss φ V n := by
  obtain ⟨a, ha, ha'⟩ := paired φ B (quadratic V) n
  rw [ha, ha', mul_left_comm κ]
  congr 1
  simp only [signal, loss, pow_one, show (1:ℕ) + 1 = 2 from rfl, pow_two, hφ,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, if_true, one_mul]
  linear_combination h

end H1Methods.SignedTransfer
