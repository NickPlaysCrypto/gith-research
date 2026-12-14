import ParityStrips.Frequency
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips

/-! One missing parity class obstructs every shorter real recurrence,
even if it is allowed to start arbitrarily late. -/

def Recurs (z : ℕ → ℝ) (r N : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n ≥ N, z (n+r) = ∑ j ∈ range r, c j * z (n+j)

def ExactOrder (z : ℕ → ℝ) (d : ℕ) : Prop :=
  (∃ c, Recurs z d 0 c) ∧ ∀ r N c, Recurs z r N c → d ≤ r

def hankel (z : ℕ → ℤ) (d l : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => z (l+i.val+j.val)

def Pattern (z : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ n, (z n : Bit) = 0 ↔ d+1 ∣ n+1

variable {z : ℕ → ℤ} {d l : ℕ}

theorem parity_matrix (hz : Pattern z d) (hl : d+1 ∣ l) (i j : Fin d) :
    (hankel z d l i j : Bit) = if i.val + j.val = d then 0 else 1 := by
  change (z (l+i.val+j.val) : Bit) = _
  have e : (z (l+i.val+j.val) : Bit) = 0 ↔ i.val+j.val = d := by
    rw [hz, Nat.add_assoc l i.val, Nat.add_assoc l, Nat.dvd_add_right hl]
    constructor
    · intro h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · intro h; rw [h]
  split
  · exact e.mpr ‹_›
  · exact (bits _).resolve_left (mt e.mp ‹_›)

theorem binary_rank (hd : 0 < d) (hz : Pattern z d) (hl : d+1 ∣ l) :
    LinearIndependent Bit ((hankel z d l).map (Int.castRingHom Bit)).col := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have eq (i : Fin d) : ∑ j : Fin d, c j * (if i.val + j.val = d then 0 else 1) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.map_apply,
      Int.coe_castRingHom, parity_matrix hz hl, Pi.zero_apply] using congrFun hc i
  have sum : ∑ j, c j = 0 := by
    simpa [fun j : Fin d => ne_of_lt j.isLt] using eq ⟨0,hd⟩
  have nz (j : Fin d) (hj : j.val ≠ 0) : c j = 0 := by
    let i : Fin d := ⟨d-j.val,by omega⟩
    have he : i.val+j.val = d := by dsimp [i]; omega
    have e := congrArg₂ (· - ·) sum (eq i)
    rw [← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ j)] at e
    · simpa [he] using e
    · intro k _ hk
      have en : i.val + k.val ≠ d := fun h => hk (Fin.ext (by omega))
      simp [en]
  intro j
  by_cases hj : j.val = 0
  · rw [sum_eq_single_of_mem j (mem_univ j)] at sum
    · exact sum
    · intro k _ hk
      exact nz k (fun e => hk (Fin.ext (e.trans hj.symm)))
  exact nz j hj

theorem real_rank (hd : 0 < d) (hz : Pattern z d) (hl : d+1 ∣ l) :
    LinearIndependent ℝ ((hankel z d l).map (Int.castRingHom ℝ)).col := by
  have hu := Matrix.linearIndependent_cols_iff_isUnit.mp (binary_rank hd hz hl)
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hn
  have hi : (hankel z d l).det ≠ 0 := fun e => hn (by rw [e, map_zero])
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hi

theorem order_from_block (u : ℕ → ℝ) {r N : ℕ} {c : ℕ → ℝ} (h : Recurs u r N c)
    (hl : N ≤ l) (hli : LinearIndependent ℝ (fun j i : Fin d => u (l+i.val+j.val))) :
    d ≤ r := by
  by_contra! hr
  let v := fun j i : Fin d => u (l+i.val+j.val)
  let j : Fin d := ⟨r,hr⟩
  change LinearIndependent ℝ v at hli
  apply hli.notMem_span j
  let col : ℕ → Fin d → ℝ := fun k i => u (l+i.val+k)
  have e : v j = ∑ k ∈ range r, c k • col k := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h (l+i.val) (by omega)
  rw [e]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  have hkr := mem_range.mp hk
  apply Submodule.subset_span
  refine ⟨⟨k,by omega⟩, ?_, rfl⟩
  intro he
  exact (ne_of_lt hkr) (congrArg Fin.val he)

theorem obstruction (hd : 0 < d) (hz : Pattern z d)
    {r N : ℕ} {c : ℕ → ℝ} (h : Recurs (fun n => (z n : ℝ)) r N c) : d ≤ r := by
  exact order_from_block _ h (Nat.le_mul_of_pos_left N (Nat.succ_pos d))
    (real_rank hd hz (dvd_mul_right _ _))

end ParityStrips
