import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Erasures in reciprocal pairs

The difference P of two positive-channel numerator polynomials has a double
zero at one. Its coefficients are the negatives of those of the opposite
difference Q in reverse order. Measuring both channels through the middle
except at one known location leaves at most two terms in P.

The statements use the degree of the *difference*. Leading terms that are
common to the two numerators cancel before applying the bound.
-/

namespace H1Methods.InverseSpectral.Reciprocal

open Polynomial

variable {R : Type*} [CommRing R] {P Q : R[X]}

/-- Expand on any finite superset of the support, including zero coefficients. -/
theorem expand_on {s : Finset ℕ} (hs : P.support ⊆ s) :
    P = ∑ i ∈ s, monomial i (P.coeff i) := by
  refine P.as_sum_support.trans (Finset.sum_subset hs ?_)
  intro i _ h
  simp [notMem_support_iff.mp h]

variable [IsDomain R] [CharZero R]

/-- An erasure has no nonzero two-term ambiguity when value and slope are fixed.
The two candidate indices may coincide, as at the middle of a reflected pair. -/
theorem two_term {i j : ℕ} (hs : P.support ⊆ {i, j})
    (hv : P.eval 1 = 0) (hd : (derivative P).eval 1 = 0) : P = 0 := by
  have e := expand_on hs
  by_cases hij : i = j
  · subst j
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self i), Finset.sum_singleton] at e
    rw [e, eval_monomial, one_pow, mul_one] at hv
    exact e.trans (by simp [hv])
  rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton] at e
  rw [e, eval_add, eval_monomial, eval_monomial, one_pow, one_pow, mul_one, mul_one] at hv
  rw [e, map_add, derivative_monomial, derivative_monomial, eval_add,
      eval_monomial, eval_monomial, one_pow, one_pow, mul_one, mul_one] at hd
  have hi : P.coeff i = 0 := by
    apply (mul_eq_zero.mp (show P.coeff i * ((i : R) - j) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr (Nat.cast_injective.ne hij))
    calc
      _ = (P.coeff i * i + P.coeff j * j) - (P.coeff i + P.coeff j) * j := by ring
      _ = 0 := by rw [hv, hd, zero_mul, sub_zero]
  rw [hi, zero_add] at hv
  exact e.trans (by simp [hi, hv])

omit [IsDomain R] [CharZero R] in
/-- A signed reflection determines the other channel, including the end indices. -/
theorem reflected_zero {n : ℕ} (hq : Q.natDegree ≤ n)
    (hr : ∀ i ≤ n, P.coeff i = -Q.coeff (n-i)) (hp : P = 0) : Q = 0 := by
  ext i
  by_cases hi : i ≤ n
  · have h := hr (n-i) (by omega)
    rw [hp, coeff_zero, Nat.sub_sub_self hi] at h
    rw [coeff_zero]
    exact neg_eq_zero.mp h.symm
  rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), coeff_zero]

/-- Recover both numerator differences from the paired prefix 0 through d
with the pair at e missing. The reflection window has length 2d+1. -/
theorem erase_one {d e : ℕ} (hp : P.natDegree ≤ 2*d) (hq : Q.natDegree ≤ 2*d)
    (hr : ∀ i ≤ 2*d, P.coeff i = -Q.coeff (2*d-i))
    (hv : P.eval 1 = 0) (hd : (derivative P).eval 1 = 0)
    (hdata : ∀ i ≤ d, i ≠ e → P.coeff i = 0 ∧ Q.coeff i = 0) :
    P = 0 ∧ Q = 0 := by
  have hs : P.support ⊆ {e, 2*d-e} := by
    intro i hi
    have hn := mem_support_iff.mp hi
    have hle := (le_natDegree_of_ne_zero hn).trans hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    apply hn
    by_cases hlow : i ≤ d
    · exact (hdata i hlow (by omega)).1
    rw [hr i hle, (hdata (2*d-i) (by omega) (by omega)).2, neg_zero]
  have z := two_term hs hv hd
  exact ⟨z, reflected_zero hq hr z⟩

/-- Injectivity for two pairs with the same correction in the reflection law.
Only the values and first derivatives at one of the first channels must agree. -/
theorem recover_pair {A B C D : R[X]} {d e : ℕ}
    (hp : (A-C).natDegree ≤ 2*d) (hq : (B-D).natDegree ≤ 2*d)
    (hr : ∀ i ≤ 2*d, A.coeff i + B.coeff (2*d-i) = C.coeff i + D.coeff (2*d-i))
    (hv : A.eval 1 = C.eval 1) (hd : (derivative A).eval 1 = (derivative C).eval 1)
    (hdata : ∀ i ≤ d, i ≠ e → A.coeff i = C.coeff i ∧ B.coeff i = D.coeff i) :
    A = C ∧ B = D := by
  suffices A-C = 0 ∧ B-D = 0 from ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
  refine erase_one (e := e) hp hq ?_ ?_ ?_ ?_
  · intro i hi
    rw [coeff_sub, coeff_sub, neg_sub, sub_eq_sub_iff_add_eq_add, hr i hi, add_comm]
  · rw [eval_sub, hv, sub_self]
  · rw [map_sub, eval_sub, hd, sub_self]
  · intro i hi he
    obtain ⟨ha,hb⟩ := hdata i hi he
    rw [coeff_sub, coeff_sub, ha, hb, sub_self, sub_self]
    exact ⟨rfl,rfl⟩

/-- Three equally spaced terms, a double zero at one, and a further root that
distinguishes the spacing. The first two tests force a multiple of
X^i (1-X^h)^2. The third test forces that multiple to vanish. -/
theorem three_term {i h : ℕ} (hh : 0 < h) (hs : P.support ⊆ {i, i+h, i+h+h})
    (hv : P.eval 1 = 0) (hd : (derivative P).eval 1 = 0)
    {z : R} (hne : z ≠ 0) (hdist : z^h ≠ 1) (hz : P.eval z = 0) : P = 0 := by
  have e := expand_on hs
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at e
  rw [e] at hv hd hz
  simp only [eval_add, eval_monomial, one_pow, mul_one] at hv
  simp only [map_add, derivative_monomial, eval_add, eval_monomial, one_pow, mul_one,
    Nat.cast_add] at hd
  have hout : P.coeff (i+h+h) = P.coeff i := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (P.coeff (i+h+h) - P.coeff i) * (h : R) = 0 from ?_)).resolve_right
      (Nat.cast_ne_zero.mpr hh.ne')
    calc
      _ = (P.coeff i * i + (P.coeff (i+h) * ((i : R) + h) +
            P.coeff (i+h+h) * ((i : R) + h + h))) -
          (P.coeff i + (P.coeff (i+h) + P.coeff (i+h+h))) * ((i : R) + h) := by ring
      _ = 0 := by rw [hd, hv, zero_mul, sub_zero]
  rw [hout] at hv
  have hmid : P.coeff (i+h) = -(P.coeff i + P.coeff i) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_left_comm]
    exact hv
  have hi : P.coeff i = 0 := by
    simp only [eval_add, eval_monomial, hout, hmid, pow_add] at hz
    have hf : P.coeff i * (z^i * (z^h - 1)^2) = 0 := by
      convert hz using 1
      ring
    exact (mul_eq_zero.mp hf).resolve_right
      (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ (sub_ne_zero.mpr hdist)))
  exact e.trans (by simp [hout, hmid, hi])

/-- Drop the middle reading as well if the numerator difference is known to
vanish at a nonzero point separating the erased index from the middle.
For lens spaces the extra point is a primitive root of the known order. -/
theorem erase_before_middle {d e : ℕ} (he : e < d)
    (hp : P.natDegree ≤ 2*d) (hq : Q.natDegree ≤ 2*d)
    (hr : ∀ i ≤ 2*d, P.coeff i = -Q.coeff (2*d-i))
    (hv : P.eval 1 = 0) (hd : (derivative P).eval 1 = 0)
    {z : R} (hne : z ≠ 0) (hdist : z^(d-e) ≠ 1) (hz : P.eval z = 0)
    (hdata : ∀ i < d, i ≠ e → P.coeff i = 0 ∧ Q.coeff i = 0) :
    P = 0 ∧ Q = 0 := by
  have hs : P.support ⊆ {e, e+(d-e), e+(d-e)+(d-e)} := by
    intro i hi
    have hn := mem_support_iff.mp hi
    have hle := (le_natDegree_of_ne_zero hn).trans hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    apply hn
    by_cases hlow : i < d
    · exact (hdata i hlow (by omega)).1
    rw [hr i hle, (hdata (2*d-i) (by omega) (by omega)).2, neg_zero]
  have zero := three_term (by omega) hs hv hd hne hdist hz
  exact ⟨zero, reflected_zero hq hr zero⟩

end H1Methods.InverseSpectral.Reciprocal
