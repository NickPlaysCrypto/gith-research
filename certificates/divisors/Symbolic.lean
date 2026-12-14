import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime

open Polynomial
namespace ProductProof

-- e = a*t + b, evaluated at X=2^t.
noncomputable def target (a b : ℕ) : ℤ[X] := C (2^b) * X^a - C 5

theorem eval_target (a b t : ℕ) :
    (target a b).eval (2^t) = (2:ℤ)^(a*t+b)-5 := by
  simp only [target,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  rw [pow_add,Nat.mul_comm a t,pow_mul,mul_comm]

theorem irreducible_target {a : ℕ} (ha : 0 < a) (b : ℕ) :
    Irreducible (target a b) := by
  have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h2 : (2:ℤ)^b ≠ 0 := pow_ne_zero _ (by decide)
  have h5 : (5:ℤ) ≠ 0 := by decide
  have hd : (C (5:ℤ)).degree < (C ((2:ℤ)^b) * X ^ a).degree := by
    rw [degree_C h5,degree_C_mul_X_pow _ h2]
    exact WithBot.coe_lt_coe.mpr ha
  have deg : (target a b).degree = ↑a := by
    rw [target,degree_sub_eq_left_of_degree_lt hd,degree_C_mul_X_pow _ h2]
  have top : (target a b).leadingCoeff = (2:ℤ)^b := by
    rw [target,leadingCoeff_sub_of_degree_lt hd,leadingCoeff_C_mul_X_pow]
  have bottom : (target a b).coeff 0 = -5 := by
    rw [target,coeff_sub,coeff_C_mul_X_pow,if_neg (by omega),coeff_C,if_pos rfl,zero_sub]
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime h5).mpr p)
  · rw [top,Ideal.mem_span_singleton]
    exact fun h => (by decide : ¬(5:ℤ) ∣ 2) (p.dvd_of_dvd_pow h)
  · intro i hi
    rw [deg] at hi
    have hi' : i < a := WithBot.coe_lt_coe.mp hi
    rw [target,coeff_sub,coeff_C_mul_X_pow,if_neg hi'.ne,coeff_C,Ideal.mem_span_singleton]
    split <;> decide
  · rw [deg]
    exact WithBot.coe_lt_coe.mpr ha
  · rw [bottom,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    decide
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro d h
    rw [C_dvd_iff_dvd_coeff] at h
    have ht : d ∣ (2:ℤ)^b := top ▸ (show d ∣ (target a b).leadingCoeff from h _)
    have hb := h 0
    rw [bottom] at hb
    have cp : IsCoprime (2:ℤ) (-5) := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    exact cp.pow_left.isUnit_of_dvd' ht hb

-- The divisor condition includes an arbitrary quotient polynomial.
theorem symbolic_obstruction {a b : ℕ} (ha : 0 < a) (t : ℕ) (blocks : List ℤ[X])
    (cover : target a b ∣ blocks.prod) :
    ∃ f ∈ blocks, ((2:ℤ)^(a*t+b)-5) ∣ f.eval (2^t) := by
  obtain ⟨f,hf,hd⟩ := (irreducible_target ha b).prime.dvd_prod_iff.mp cover
  refine ⟨f,hf,?_⟩
  rw [← eval_target]
  exact map_dvd (evalRingHom ((2:ℤ)^t)) hd

theorem no_small_blocks {a b : ℕ} (ha : 0 < a) (t : ℕ) (blocks : List ℤ[X])
    (small : ∀ f ∈ blocks, 0 < f.eval (2^t) ∧ f.eval (2^t) < (2:ℤ)^(a*t+b)-5) :
    ¬ target a b ∣ blocks.prod := by
  intro h
  obtain ⟨f,hf,hd⟩ := symbolic_obstruction ha t blocks h
  have hs := small f hf
  exact (not_le_of_gt hs.2) (Int.le_of_dvd hs.1 hd)

#print axioms irreducible_target
#print axioms symbolic_obstruction
#print axioms no_small_blocks
end ProductProof
