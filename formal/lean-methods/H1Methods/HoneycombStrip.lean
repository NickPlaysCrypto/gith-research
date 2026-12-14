import H1Methods.SignedTransfer
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# An exact one-row test for signed transfers

The ordinary column is C. A block at denominator m ≥ 2 is the filled
or marked pair followed by k = m−2 ordinary columns. The readout is the
Perron projection scaled by 2√3. All statements start from the specified
matrices. No passage to an infinite-height lattice is assumed.
-/

namespace H1Methods.HoneycombStrip

open SignedTransfer

noncomputable section

def column : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 2, 1]
def filled : Matrix (Fin 2) (Fin 2) ℝ := !![37, 15; 21, 9]
def marked : Matrix (Fin 2) (Fin 2) ℝ := !![7, 4; 5, 3]

def readout : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X := (Real.sqrt 3 + 1) * X 0 0 + 2 * X 0 1 + X 1 0 + (Real.sqrt 3 - 1) * X 1 1
  map_add' X Y := by simp; ring
  map_smul' a X := by simp; ring

theorem normalization : readout 1 = 2 * Real.sqrt 3 := by
  simp [readout]
  ring

/-- The readout selects the growing eigenvalue on either side. -/
theorem perron (X : Matrix (Fin 2) (Fin 2) ℝ) :
    readout (column * X) = (2 + Real.sqrt 3) * readout X ∧
    readout (X * column) = (2 + Real.sqrt 3) * readout X := by
  constructor <;> simp only [readout, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Fin.sum_univ_two] <;> simp [column] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

/-- On the entire two-dimensional column algebra the two first responses
are integer multiples of the same determinant. -/
theorem first_pair (a b : ℝ) :
    let X := a • column + b • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    signal readout (filled * X) (marked * X) 1 = 30 * X.det ∧
    loss readout (filled * X) 1 = 109 * X.det := by
  dsimp only
  constructor <;>
    simp only [signal, loss, readout, LinearMap.coe_mk, AddHom.coe_mk, pow_one,
      show (1:ℕ) + 1 = 2 from rfl, pow_two, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply] <;>
    simp [column, filled, marked] <;> ring_nf
  norm_num [Real.sq_sqrt]
  ring

/-- The first observations do not depend on the number of ordinary columns. -/
theorem first_constant (k : ℕ) :
    signal readout (filled * column ^ k) (marked * column ^ k) 1 = 30 ∧
    loss readout (filled * column ^ k) 1 = 109 := by
  obtain ⟨a, b, he⟩ := span_pow (quadratic column) k
  have hdet : column.det = 1 := by norm_num [column, Matrix.det_fin_two]
  have h := first_pair a b
  dsimp only at h
  rwa [← he, Matrix.det_pow, hdet, one_pow, mul_one, mul_one] at h

theorem strip_law (k n : ℕ) :
    109 * signal readout (filled * column ^ k) (marked * column ^ k) n =
    30 * loss readout (filled * column ^ k) n := by
  apply propagate _ _ (quadratic _)
  rw [(first_constant k).1, (first_constant k).2]
  norm_num

def admissible (X : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < X 0 0 ∧ ∀ i j, 0 ≤ X i j

theorem admissible_mul {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : admissible X) (hy : admissible Y) : admissible (X * Y) := by
  constructor
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg (mul_pos hx.1 hy.1) (mul_nonneg (hx.2 _ _) (hy.2 _ _))
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hx.2 _ _) (hy.2 _ _)

theorem admissible_pow {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : admissible X) (n : ℕ) : admissible (X ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨by simp, fun i j => ?_⟩
    simp only [Matrix.one_apply]
    split <;> simp
  | succ n ih => rw [pow_succ]; exact admissible_mul ih hx

theorem count_pos (k n : ℕ) : 0 < readout ((filled * column ^ k) ^ n) := by
  have hc : admissible column := by
    refine ⟨by norm_num [column], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [column]
  have hf : admissible filled := by
    refine ⟨by norm_num [filled], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [filled]
  obtain ⟨h, hn⟩ := admissible_pow (admissible_mul hf (admissible_pow hc k)) n
  have hr : 1 < Real.sqrt 3 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) h) (mul_nonneg (by norm_num) (hn 0 1))) (hn 1 0))
      (mul_nonneg (sub_nonneg.mpr hr.le) (hn 1 1))

/-- Reconstruct the probability difference and both successive growth factors.
A common physical normalization of V and B scales both sides equally. -/
theorem normalized (k n : ℕ) :
    let V := filled * column ^ k
    signal readout V (marked * column ^ k) n / readout (V ^ n) =
      (60 * Real.sqrt 3 / 109) *
        (readout V / readout 1 - readout (V ^ (n+1)) / readout (V ^ n)) := by
  have hg := (count_pos k n).ne'
  have h := strip_law k n
  unfold loss at h
  rw [normalization] at h
  dsimp only
  rw [normalization]
  have hr : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  field_simp
  linarith

end

end H1Methods.HoneycombStrip
