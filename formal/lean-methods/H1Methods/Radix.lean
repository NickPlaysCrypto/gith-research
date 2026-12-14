import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Mixed radix determinants and binary incidence correction, inspired by MO 261481.
The algebraic lemmas use general radices and impose no positivity or digit bound. -/

namespace H1Methods.Radix

open Matrix Finset

variable {n : ℕ} {R I J : Type*} [CommRing R]

/-- The last radix only bounds the last digit, so the matrix needs n multipliers. -/
def companion (d : Fin (n+1) → R) (q : Fin n → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => Fin.cases (d i) (fun k =>
    (if i = k.succ then 1 else 0) - (if i = k.castSucc then q k else 0)) j

/-- One weighted row operation reads the represented value, even across changes of base. -/
theorem readout (d : Fin (n+1) → R) (q : Fin n → R) (w : Fin (n+1) → R)
    (h0 : w 0 = 1) (hw : ∀ j : Fin n, w j.succ = w j.castSucc * q j) :
    (companion d q).det = ∑ i, w i * d i := by
  let A := companion d q
  let B := A.updateRow 0 (∑ i, w i • A i)
  have hdet : B.det = A.det := by
    simp only [B, det_updateRow_sum, h0, one_smul]
  have hz (j : Fin n) : B 0 j.succ = 0 := by
    simp [B, A, companion, Finset.sum_apply, mul_sub, sum_sub_distrib, hw]
  have hfirst : B 0 0 = ∑ i, w i * d i := by
    simp [B, A, companion, Finset.sum_apply]
  have ht : B.submatrix Fin.succ Fin.succ |>.IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hij : i ≠ j := by omega
    have hij' : i.succ ≠ j.castSucc := by
      intro e
      have he := congrArg Fin.val e
      simp only [Fin.val_succ, Fin.val_castSucc] at he
      omega
    simp [B, A, companion, hij, hij']
  have hminor : (B.submatrix Fin.succ Fin.succ).det = 1 := by
    rw [det_of_isUpperTriangular ht]
    apply prod_eq_one
    intro i _
    have hi : i.succ ≠ i.castSucc := by
      intro e
      simpa using congrArg Fin.val e
    simp [B, A, companion, hi]
  change A.det = _
  rw [← hdet, det_succ_row_zero, Fin.sum_univ_succ]
  simp [hz, hfirst, Fin.succAbove_zero, hminor]

variable [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

/-- Verify a symbolic table W of intermediate rows without an inverse or division. -/
theorem eliminate (U : Matrix I I R) (W Y : Matrix I J R) (X : Matrix J I R)
    (Z : Matrix J J R) (hu : U.det = 1) (hy : U * W = Y) :
    (fromBlocks U Y X Z).det = (Z - X * W).det := by
  have he : fromBlocks U Y X Z * fromBlocks 1 (-W) 0 1 =
      fromBlocks U 0 X (Z - X * W) := by
    simp [fromBlocks_multiply, hy, sub_eq_add_neg, add_comm]
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    hu, det_one, one_mul, mul_one] using congrArg Matrix.det he

omit [DecidableEq J] [Fintype J] in
/-- Binary incidence rows give the required independent shifts once the
same unwanted row has been subtracted at every output. -/
theorem uniform_correction (C : Matrix I I R) (S : Matrix I J R) (q : R)
    (h : C * C.transpose = q • (1 + Matrix.of fun _ _ => 1)) :
    C * (C.transpose * S) - (Matrix.of fun _ j => q * ∑ i, S i j) = q • S := by
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    smul_add, add_sub_assoc]
  have hc : q • ((Matrix.of fun (_ _ : I) => (1 : R)) * S) =
      Matrix.of fun _ j => q * ∑ i, S i j := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hc, sub_self, add_zero]

/-- Combine the auxiliary block and the digit readout. -/
theorem packed (U : Matrix I I R) (W Y : Matrix I (Fin (n+1)) R)
    (X : Matrix (Fin (n+1)) I R) (Z : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (d w : Fin (n+1) → R) (q : Fin n → R)
    (hu : U.det = 1) (hy : U * W = Y) (hx : Z - X * W = companion d q)
    (h0 : w 0 = 1) (hw : ∀ j : Fin n, w j.succ = w j.castSucc * q j) :
    (fromBlocks U Y X Z).det = ∑ i, w i * d i := by
  rw [eliminate U W Y X Z hu hy, hx, readout d q w h0 hw]

end H1Methods.Radix
