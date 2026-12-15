import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MvPolynomial
namespace PhysicsLab.NestedHorizons

theorem cheap_product_coeff {σ : Type} {K : Type} [Field K] (i : σ)
    (m : σ →₀ ℕ) (d : ℕ) (absent : i ∉ m.support)
    (weight : (∑ j ∈ m.support, m j) = d) (P R A : MvPolynomial σ K) (k : K)
    (shape : P = C k + X i * R) (deg : P.totalDegree = d + 1)
    (cheap : (P*A).totalDegree < 2*d+1) : coeff m (P*A) = 0 := by
  classical
  by_cases ha : A = 0
  · simp [ha]
  have hp : P ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at deg
    omega
  rw [totalDegree_mul_of_isDomain hp ha, deg] at cheap
  have hz : coeff m A = 0 := coeff_eq_zero_of_totalDegree_lt (by rw [weight]; omega)
  rw [shape, add_mul, mul_assoc (X i), coeff_add, coeff_C_mul, hz, coeff_X_mul', if_neg absent]
  simp

theorem direct_height {σ : Type} {K : Type} [Field K] (i : σ)
    (m : σ →₀ ℕ) (d : ℕ) (absent : i ∉ m.support)
    (weight : (∑ j ∈ m.support, m j) = d)
    (P Q R S A B T : MvPolynomial σ K) (k l : K)
    (pform : P = C k + X i * R) (qform : Q = C l + X i * S)
    (dp : P.totalDegree = d + 1) (dq : Q.totalDegree = d + 1)
    (detected : coeff m T ≠ 0) (cert : T = P*A + Q*B) :
    2*d+1 ≤ max (P*A).totalDegree (Q*B).totalDegree := by
  by_contra! bad
  obtain ⟨ha,hb⟩ := max_lt_iff.mp bad
  apply detected
  rw [cert, coeff_add, cheap_product_coeff i m d absent weight P R A k pform dp ha,
      cheap_product_coeff i m d absent weight Q S B l qform dq hb, add_zero]

theorem cancel_modes {K : Type} [CommRing K] (a b o w u : K) :
    ((3*o-a)*(w-a)-o*w*u) - ((3*o-b)*(w-b)-o*w*u) =
      (b-a)*(w-(a+b-3*o)) := by
  ring

theorem reuse_modes {K : Type} [CommRing K] (a b o w u : K) :
    (3*o-a-o*u)*(w-(a+b-3*o)) - ((3*o-a)*(w-a)-o*w*u) =
      o*(a+b-3*o)*u - (3*o*(a+b-3*o)-a*b) := by
  ring

theorem missing_mode (z o c w : ℝ) (mode : (3*o-z)*(w-z) = c*(1+c)*o*w)
    (margin : 0 < (3-c-c^2)*o-z) :
    w = z*(3*o-z)/((3-c-c^2)*o-z) := by
  apply (eq_div_iff (ne_of_gt margin)).2
  linear_combination mode

theorem nonphysical_twin (c : ℝ) (hc : 0 < c) :
    (-1-c)*(1+(-1-c)) = c*(1+c) ∧ -1-c < 0 := by
  exact ⟨by ring, by linarith⟩

end PhysicsLab.NestedHorizons
