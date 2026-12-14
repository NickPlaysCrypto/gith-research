import DimerBounds.Hankel

/-! A finite positive mixture has one independent Hankel column per distinct base.
Repeated bases are allowed. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
open Polynomial Matrix

variable {s : ℕ}

def testPolynomial (v : Fin s → ℝ) : ℝ[X] :=
  ∑ i, C (v i) * X ^ i.val

lemma testPolynomial_coeff (v : Fin s → ℝ) (i : Fin s) :
    (testPolynomial v).coeff i.val = v i := by
  simp [testPolynomial, finsetSum_coeff, Fin.val_inj]

lemma testPolynomial_small (v : Fin s → ℝ) (hne : v ≠ 0) :
    (testPolynomial v).natDegree < s := by
  have hs : 0 < s := by
    by_contra! hh
    exact hne (funext fun i => by have := i.isLt; omega)
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hs (by decide : 0 < 1))
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le (v i) i.val).trans (by have := i.isLt; omega)

variable {ι : Type} [Fintype ι] {z : ℕ → ℝ} {d b : ι → ℝ}

lemma quadratic_form (h : ∀ n, z (2*n) = ∑ i, b i * (d i)^n)
    (v : Fin s → ℝ) :
    (∑ j, v j * ((evenHankel z s).mulVec v) j) =
      ∑ i, b i * ((testPolynomial v).eval (d i))^2 := by
  have inner (j : Fin s) :
      (evenHankel z s).mulVec v j = ∑ i, b i * d i ^ j.val * (testPolynomial v).eval (d i) := by
    simp only [mulVec, dotProduct, evenHankel, Matrix.of_apply, h, pow_add, sum_mul,
      testPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  simp only [inner, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [pow_two]
  let p := (testPolynomial v).eval (d i)
  change (∑ j, v j * (b i * d i ^ j.val * p)) = b i * ((testPolynomial v).eval (d i) * p)
  conv_rhs => arg 2; arg 1; unfold testPolynomial; rw [eval_finsetSum]
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by rw [eval_mul, eval_C, eval_pow, eval_X]; ring

theorem positive_mixture_minor
    (h : ∀ n, z (2*n) = ∑ i, b i * (d i)^n)
    (hb : ∀ i, 0 < b i) (hs : s ≤ (univ.image d).card) :
    (evenHankel z s).det ≠ 0 := by
  have ker (v : Fin s → ℝ) (hv : (evenHankel z s).mulVec v = 0) : v = 0 := by
    by_contra hn
    have hp : testPolynomial v ≠ 0 := by
      intro e
      exact hn (funext fun i => by rw [← testPolynomial_coeff v i, e, coeff_zero]; rfl)
    have hz := (quadratic_form h v).symm
    rw [hv] at hz
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hz
    have allZero := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))).mp hz
    have sub : univ.image d ⊆ (testPolynomial v).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (allZero i hi)).resolve_left (hb i).ne')
    exact (testPolynomial_small v hn).not_ge
      (hs.trans ((card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v u he
  apply sub_eq_zero.mp
  exact ker _ (by rw [mulVec_sub, he, sub_self])

end DimerStrip
