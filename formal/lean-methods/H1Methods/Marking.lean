import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
Keep the degree contributed by the first factor as a second exponent.
The outer polynomial variable records total degree and the inner variable
records the degree of that first factor.
-/

namespace H1Methods.Marking

open Polynomial

variable {R : Type*} [Semiring R]

/-- Replace each term aᵢ Xⁱ by (aᵢ Yⁱ) Xⁱ. -/
noncomputable def mark (p : R[X]) : R[X][X] :=
  p.sum fun i a => monomial i (monomial i a)

theorem coeff_mark (p : R[X]) (i : ℕ) :
    (mark p).coeff i = monomial i (p.coeff i) := by
  rw [mark, coeff_sum, sum_def]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · next h => simp [notMem_support_iff.mp h]

/-- [Yⁱ Xⁱ⁺ʲ] p(XY) q(X) = [Xⁱ] p · [Xʲ] q, with the order preserved. -/
theorem isolate (p q : R[X]) (i j : ℕ) :
    ((mark p * q.map C).coeff (i + j)).coeff i = p.coeff i * q.coeff j := by
  rw [coeff_mul, finsetSum_coeff, Finset.sum_eq_single (i, j)]
  · rw [coeff_mark, coeff_map, coeff_mul_C, coeff_monomial_same]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = i + j := Finset.mem_antidiagonal.mp hab
    have hai : a ≠ i := by
      intro h
      exact hne (Prod.ext h (show b = j by omega))
    rw [coeff_mark, coeff_map, coeff_mul_C, coeff_monomial, if_neg hai, zero_mul]
  · simp [Finset.mem_antidiagonal]

/-- Both divisibility orders survive in the isolated coefficient even when
other terms of the unmarked convolution are units. -/
theorem isolate_dvd {S : Type*} [CommSemiring S] {p q : S[X]} {a : S} {i j m n : ℕ}
    (hp : a ^ m ∣ p.coeff i) (hq : a ^ n ∣ q.coeff j) :
    a ^ (m + n) ∣ ((mark p * q.map C).coeff (i + j)).coeff i := by
  rw [isolate, pow_add]
  exact mul_dvd_mul hp hq

end H1Methods.Marking
