import DimerTransfer.Sections
import Mathlib.Tactic.LinearCombination

/-! Removing square roots, including at signed ends. The right-weighted
transfer charges the outgoing mask. The final step has no such charge. -/
noncomputable section
open Finset Real
open scoped Classical
namespace DimerTransfer

variable {ι : Type*} [Fintype ι]

def plain (m : Finset ι → ℝ) (A B : Finset ι) : ℝ :=
  if Disjoint A B then m (univ \ (A ∪ B)) else 0

def rightK (d m : Finset ι → ℝ) (A B : Finset ι) : ℝ := d B * plain m A B

def splitEnd (d h : Finset ι → ℝ) (I : Finset ι) := h I / √(d I)

def openSum (d m h : Finset ι → ℝ) (n : ℕ) :=
  dot h (orbit (rightK d m) (op (plain m) h) n)

variable {d : Finset ι → ℝ}

lemma slice_product (hd : ∀ I, 0 < d I) (m : Finset ι → ℝ) (A B : Finset ι) :
    slice d m A B = √(d A) * √(d B) * plain m A B := by
  unfold slice plain
  rw [sqrt_mul (hd A).le]
  split <;> simp

lemma conjugate_orbit (hd : ∀ I, 0 < d I) (m v : Finset ι → ℝ) (n : ℕ) (A : Finset ι) :
    orbit (slice d m) (fun I => √(d I) * v I) n A =
    √(d A) * orbit (rightK d m) v n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [orbit, orbit, op, op, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [ih, slice_product hd, rightK]
    linear_combination √(d A) * plain m A B * orbit (rightK d m) v n B *
      Real.sq_sqrt (hd B).le

lemma orbit_scale (K : ι → ι → ℝ) (v : ι → ℝ) (t : ℝ) (n : ℕ) (i : ι) :
    orbit K (fun j => t * v j) n i = t * orbit K v n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [orbit, orbit, op, op, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ih, mul_left_comm]

theorem trace_conjugate (hd : ∀ I, 0 < d I) (m : Finset ι → ℝ) (n : ℕ) :
    periodic (slice d m) n = periodic (rightK d m) n := by
  refine sum_congr rfl fun A _ => ?_
  have e : basisVec A = (fun I => √(d I) * ((√(d A))⁻¹ * basisVec A I)) := by
    funext I
    by_cases h : A = I
    · subst I; rw [← mul_assoc, mul_inv_cancel₀ (sqrt_pos_of_pos (hd A)).ne', one_mul]
    · simp [basisVec, h]
  calc
    _ = orbit (slice d m) (fun I => √(d I) * ((√(d A))⁻¹ * basisVec A I)) n A :=
      congrArg (fun v => orbit (slice d m) v n A) e
    _ = _ := by
      rw [conjugate_orbit hd, orbit_scale, ← mul_assoc,
          mul_inv_cancel₀ (sqrt_pos_of_pos (hd A)).ne', one_mul]

/-- Exact cancellation at both ends. Works with negative h and for length
one as well as all the slab lengths used in the cubic proof. -/
theorem open_identity (hd : ∀ I, 0 < d I) (m h : Finset ι → ℝ) (n : ℕ) :
    moment (slice d m) (splitEnd d h) (n+1) = openSum d m h n := by
  have e : orbit (slice d m) (splitEnd d h) 1 =
      fun I => √(d I) * op (plain m) h I := by
    funext A
    rw [orbit, orbit, op, op, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [slice_product hd, splitEnd]
    have hn := (sqrt_pos_of_pos (hd B)).ne'
    field_simp
  rw [moment, Nat.add_comm n, orbit_add, e, openSum]
  refine sum_congr rfl fun A _ => ?_
  rw [conjugate_orbit hd, splitEnd]
  have hn := (sqrt_pos_of_pos (hd A)).ne'
  field_simp

theorem six_symmetric_trace (n : ℕ) :
    periodic (slice (sectionD ({0,5} : Finset (Fin 6))) (sectionM {0,5})) n =
    periodic six n := by
  rw [trace_conjugate (sectionD_pos _)]
  have e : rightK (sectionD ({0,5} : Finset (Fin 6))) (sectionM {0,5}) = six := by
    funext A B
    unfold six rightK plain
    split
    · congr 2
      ext i
      simp
    · rw [mul_zero]
  rw [e]

end DimerTransfer
