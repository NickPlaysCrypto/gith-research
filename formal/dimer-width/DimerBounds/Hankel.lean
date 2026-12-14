import DimerStrip
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.FieldSimp

/-! Even Hankel minors for the *direct* rectangular partition function.
The exception polynomial has integral coefficients and is computable by finite sums. -/
open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
open Polynomial Module

def evenHankel (z : ℕ → ℝ) (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => z (2*(i.val+j.val))

theorem remove_delay {w r N : ℕ} {a : ℝ} {c : ℕ → ℝ} (ha : 0 < a)
    (h : Recurs (partition w a) r N c) : Recurs (partition w a) r 0 c := by
  rw [partition_eq] at h ⊢
  have hz (k : ℕ) : ∀ A, defect w a r c k A = 0 := by
    induction k with
    | zero => exact lift_recurrence ha h
    | succ k ih =>
      rw [← defect_step]
      intro A
      simp [step, ih]
  intro n _
  exact sub_eq_zero.mp (hz n ∅)

/-- Every sampled column, including every even column, is spanned by r ordinary shifts. -/
theorem shift_bound {z : ℕ → ℝ} {r s : ℕ} {c : ℕ → ℝ}
    (h : Recurs z r 0 c) (hd : (evenHankel z s).det ≠ 0) : s ≤ r := by
  let v (k : ℕ) : Fin s → ℝ := fun i => z (2*i.val+k)
  let b (j : Fin r) := v j.val
  let W := Submodule.span ℝ (Set.range b)
  have hv (k : ℕ) : v k ∈ W := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < r
      · exact Submodule.subset_span (Set.mem_range_self (f := b) ⟨k,hk⟩)
      have eq : v k = ∑ j ∈ range r, c j • v (k-r+j) := by
        ext i
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [show 2*i.val + k = 2*i.val + (k-r) + r by omega, h _ (Nat.zero_le _)]
        simp only [Nat.add_assoc]
      rw [eq]
      exact W.sum_mem fun j hj => W.smul_mem _ (ih _ (by have := mem_range.mp hj; omega))
  have hsub : Submodule.span ℝ (Set.range (evenHankel z s).col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : (evenHankel z s).col j = v (2*j.val) := by
      ext i
      simp [evenHankel, v, Nat.mul_add]
    exact eq.symm ▸ hv (2*j.val)
  have li := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hdim := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card li, Fintype.card_fin] at hdim
  have hr := finrank_range_le_card (R := ℝ) b
  rw [Fintype.card_fin] at hr
  exact hdim.trans hr

def layoutPolynomial (w n : ℕ) : ℤ[X] :=
  ∑ q : Layout w n, if Covered ∅ q then X ^ vacancies q else 0

def minorPolynomial (w s : ℕ) : ℤ[X] :=
  (Matrix.of fun i j : Fin s => layoutPolynomial w (2*(i.val+j.val))).det

theorem minor_eval (w s : ℕ) (a : ℝ) :
    (minorPolynomial w s).eval₂ (algebraMap ℤ ℝ) a = (evenHankel (partition w a) s).det := by
  let f := eval₂RingHom (algebraMap ℤ ℝ) a
  change f (minorPolynomial w s) = _
  rw [minorPolynomial, RingHom.map_det]
  congr 1
  ext i j
  change f (layoutPolynomial w _) = partition w a _
  rw [layoutPolynomial, map_sum, partition]
  apply sum_congr rfl
  intro q _
  split <;> simp [f]

def GenericBound (w s : ℕ) : Prop :=
  ∃ E : Set ℝ, E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℤ a) ∧
    ∀ a : ℝ, 0 < a → a ∉ E → ∀ (r N : ℕ) (c : ℕ → ℝ), Recurs (partition w a) r N c → s ≤ r

/-- A single nonzero determinant at ANY activity gives a generic tail bound. -/
theorem generic_of_minor {w s : ℕ} {b : ℝ}
    (h : (evenHankel (partition w b) s).det ≠ 0) : GenericBound w s := by
  let p := minorPolynomial w s
  let q := p.map (algebraMap ℤ ℝ)
  have ev (a : ℝ) : q.eval a = (evenHankel (partition w a) s).det := by
    unfold q
    rw [eval_map]
    exact minor_eval w s a
  have hq : q ≠ 0 := fun e => h (by rw [← ev, e, eval_zero])
  have hp : p ≠ 0 := fun e => hq (by simp [q,e])
  refine ⟨{a | q.IsRoot a}, finite_setOfPred_isRoot hq, ?_, ?_⟩
  · intro a ha
    refine ⟨p, hp, ?_⟩
    change q.eval a = 0 at ha
    rw [aeval_def, ← eval_map]
    exact ha
  intro a ha he r N c recu
  apply shift_bound (remove_delay ha recu)
  rw [← ev]
  exact he

end DimerStrip
