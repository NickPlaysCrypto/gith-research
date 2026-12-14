import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite real transfers. Boundary vectors are allowed to have either sign. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer

variable {ι : Type*} [Fintype ι]

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def gram (u : ℕ → ι → ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ i j, dot (u i) (u j) = s (i+j)

def symmetric (K : ι → ι → ℝ) : Prop := ∀ i j, K i j = K j i

def op (K : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ := ∑ j, K i j * v j

def orbit (K : ι → ι → ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n+1 => op K (orbit K v n)

def moment (K : ι → ι → ℝ) (v : ι → ℝ) (n : ℕ) : ℝ := dot v (orbit K v n)

def basisVec (i j : ι) : ℝ := if i = j then 1 else 0

def periodic (K : ι → ι → ℝ) (n : ℕ) : ℝ := ∑ i, orbit K (basisVec i) n i

lemma dot_self (x : ι → ℝ) : dot x x = ∑ i, x i ^ 2 := by simp [dot, sq]

lemma dot_nonneg (x : ι → ℝ) : 0 ≤ dot x x := by
  rw [dot_self]
  exact sum_nonneg fun i _ => sq_nonneg _

lemma dot_zero (x : ι → ℝ) (h : dot x x = 0) : ∀ i, x i = 0 := by
  rw [dot_self, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))] at h
  intro i
  exact sq_eq_zero_iff.mp (h i (mem_univ _))

lemma dot_basis (i : ι) (x : ι → ℝ) : dot (basisVec i) x = x i := by
  simp [dot, basisVec]

variable {K : ι → ι → ℝ}

lemma move_step (h : symmetric K) (x y : ι → ℝ) : dot (op K x) y = dot x (op K y) := by
  simp only [dot, op, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

theorem orbit_gram (h : symmetric K) (v : ι → ℝ) : gram (orbit K v) (moment K v) := by
  intro i j
  induction i generalizing j with
  | zero => simp [orbit, moment]
  | succ i ih =>
    rw [orbit, move_step h, ← show orbit K v (j+1) = op K (orbit K v j) from rfl,
        ih, Nat.succ_add, Nat.add_succ]

lemma orbit_add (K : ι → ι → ℝ) (v : ι → ℝ) (n m : ℕ) :
    orbit K v (n+m) = orbit K (orbit K v n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, orbit, ih]; rfl

lemma orbit_flip (h : symmetric K) (n : ℕ) (x y : ι → ℝ) :
    dot (orbit K x n) y = dot x (orbit K y n) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [orbit, move_step h, ih]
    rw [show orbit K y (n+1) = orbit K (op K y) n by
      rw [Nat.add_comm, orbit_add]; rfl]

variable {u : ℕ → ι → ℝ} {s : ℕ → ℝ}

theorem gap_identity (g : gram u s) (j : ℕ) (t : ℝ) :
    dot (fun i => u (j+2) i - t * u j i) (fun i => u (j+2) i - t * u j i) =
      s (2*j+4) - 2*t*s (2*j+2) + t^2*s (2*j) := by
  rw [show 2*j+4 = j+2+(j+2) by omega, show 2*j+2 = j+2+j by omega,
      show 2*j = j+j by omega, ← g, ← g, ← g]
  simp only [dot, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Propagate a lower Rayleigh quotient by the squared residual. No
division by later moments and no assumption of invertibility. -/
theorem growth (g : gram u s) (j n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : t * s (2*j) ≤ s (2*j+2)) :
    t^n * s (2*j) ≤ s (2*(j+n)) ∧ t * s (2*(j+n)) ≤ s (2*(j+n)+2) := by
  induction n with
  | zero => simpa using And.intro (le_refl (s (2*j))) h
  | succ n ih =>
    rw [show 2*(j+n.succ) = 2*(j+n)+2 by omega]
    constructor
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.1 ht).trans ih.2
    · have hp := dot_nonneg (fun i => u (j+n+2) i - t * u (j+n) i)
      rw [gap_identity g] at hp
      rw [show 2*(j+n)+2+2 = 2*(j+n)+4 by omega]
      linarith only [hp, mul_le_mul_of_nonneg_left ih.2 ht]

lemma norm_le_trace (h : symmetric K) (v : ι → ℝ) (n : ℕ) :
    dot (orbit K v n) (orbit K v n) ≤ periodic K (2*n) * dot v v := by
  rw [dot_self, periodic, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he := orbit_gram h (basisVec i) n n
  rw [moment, dot_basis, ← two_mul] at he
  rw [← he, ← dot_basis i (orbit K v n), ← orbit_flip h, dot_self, dot_self]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- A periodic trace bound from any even moment, including signed trials. -/
theorem cut (h : symmetric K) (v : ι → ℝ) (j n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hp : 0 < moment K v (2*j)) (hr : t * moment K v (2*j) ≤ moment K v (2*j+2)) :
    t^n ≤ periodic K (2*n) := by
  have g := orbit_gram h v
  have b := norm_le_trace h (orbit K v j) n
  rw [← orbit_add, g, g, ← two_mul, ← two_mul] at b
  exact le_of_mul_le_mul_right ((growth g j n ht hr).1.trans b) hp

/-- Directed or symmetric transfer. A positive supersolution controls each
diagonal entry of every power, even for a reducible matrix. -/
theorem upper_trace (hk : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {q : ℝ} (hq : 0 ≤ q) (hu : ∀ i, op K v i ≤ q * v i) (n : ℕ) :
    periodic K n ≤ Fintype.card ι * q^n := by
  have b (i : ι) (m : ℕ) (j : ι) : orbit K (basisVec i) m j * v i ≤ q^m * v j := by
    induction m generalizing j with
    | zero =>
      simp only [orbit, basisVec, pow_zero, one_mul]
      split
      · subst j; simp
      · simpa using (hv j).le
    | succ m ih =>
      rw [orbit, op, sum_mul, pow_succ, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu j) (pow_nonneg hq m))
      rw [op, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [mul_assoc, mul_left_comm (q^m)]
      exact mul_le_mul_of_nonneg_left (ih k) (hk j k)
  calc
    periodic K n ≤ ∑ _i : ι, q^n :=
      sum_le_sum fun i _ => le_of_mul_le_mul_right (b i n i) (hv i)
    _ = _ := by simp

end DimerTransfer
