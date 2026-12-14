import GroupRank
import PowerDegree

/-! Exponential degree of the normalized discrete-field equation. -/

noncomputable section

namespace GroupDegree

open Polynomial Finset GroupRank PowerDegree

variable {K : Type*} [Field K] {d : ℕ}

/-- Treating the unknown Z as the coefficient indeterminate and T as
the polynomial variable, this is Z A(T) + B(T). -/
def family (r b : Fin d → K) : K[X][X] :=
  Bivariate.swap (C (den r) * X + C (num r b))

theorem family_coeff (r b : Fin d → K) (i : ℕ) :
    (family r b).coeff i = C ((den r).coeff i) * X + C ((num r b).coeff i) := by
  rw [family, map_add, map_mul, Bivariate.swap_Y, Bivariate.swap_C, Bivariate.swap_C,
    coeff_add, coeff_mul_C, coeff_map, coeff_map]

theorem family_support (r b : Fin d → K) {i : ℕ} (ha : (den r).coeff i ≠ 0) :
    (family r b).coeff i ≠ 0 := by
  intro h
  rw [family_coeff] at h
  have h' := congrArg (fun f : K[X] => f.coeff 1) h
  exact ha (by simpa [coeff_add, coeff_C_mul, coeff_C] using h')

theorem family_degree (r b : Fin d → K) : (family r b).natDegree = d := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [family_coeff, coeff_eq_zero_of_natDegree_lt ((den_degree r).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((num_degree r b).trans_lt hi)]
    simp
  · apply le_natDegree_of_ne_zero
    apply family_support
    have hn : den r ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => (monic_X_add_C _).ne_zero
    have h : (den r).coeff (den r).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
    rwa [den_degree] at h

def law (r b : Fin d → K) : (RatFunc K)[X] :=
  (family r b).map (algebraMap K[X] (RatFunc K))

theorem law_degree (r b : Fin d → K) : (law r b).natDegree = d := by
  rw [law, natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K), family_degree]

theorem law_irreducible (hd : 0 < d) {r b : Fin d → K} (hr : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    Irreducible (law r b) := by
  have hi : Irreducible (family r b) := by
    rw [family, MulEquiv.irreducible_iff]
    exact group_irreducible hr hn hb
  have hprim := hi.isPrimitive (by rw [family_degree]; exact hd.ne')
  exact (hprim.irreducible_iff_irreducible_map_fraction_map).mp hi

theorem law_support (r b : Fin d → K) {i : ℕ} (hi : (den r).coeff i ≠ 0) :
    (law r b).coeff i ≠ 0 := by
  rw [law, coeff_map]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (family_support r b hi)

theorem linear_coeff_pos (r : Fin d → ℝ) (hr : ∀ i, 0 < r i) (hd : 0 < d) :
    0 < (den r).coeff 1 := by
  have h (s : Finset (Fin d)) :
      0 < (∏ j ∈ s, (X + C (r j))).coeff 0 ∧
      0 ≤ (∏ j ∈ s, (X + C (r j))).coeff 1 ∧
      (s.Nonempty → 0 < (∏ j ∈ s, (X + C (r j))).coeff 1) := by
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert i s hi ih =>
      rw [prod_insert hi, mul_comm, mul_add, coeff_add, coeff_mul_X_zero, coeff_mul_C,
        coeff_add, coeff_mul_X, coeff_mul_C, zero_add]
      have hp := add_pos_of_pos_of_nonneg ih.1 (mul_nonneg ih.2.1 (hr i).le)
      exact ⟨mul_pos ih.1 (hr i), hp.le, fun _ => hp⟩
  exact (h univ).2.2 ⟨⟨0, hd⟩, mem_univ _⟩

theorem period_one (r b : Fin d → ℝ) (hr : ∀ i, 0 < r i) (hd : 0 < d) :
    period (law r b) = 1 :=
  dense_period (law_support r b (linear_coeff_pos r hr hd).ne')

/-- At any power relation the degree cost is at least the group count.
The linear-coefficient condition holds in particular at positive real rates. -/
theorem group_bound {L : Type*} [Field L] [CharZero K] [Algebra (RatFunc K) L]
    [IsAlgClosed L] [Normal (RatFunc K) L] (hd : 0 < d) {r b : Fin d → K}
    (hr : Function.Injective r) (hn : ∀ i, r i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h1 : (den r).coeff 1 ≠ 0) {u v : L} (hu : aeval u (law r b) = 0) (hun : u ≠ 0)
    {q : (RatFunc K)[X]} (hq : q ≠ 0) (hv : aeval v q = 0)
    {c : RatFunc K} (hc : c ≠ 0) {k : ℤ} {N : ℕ}
    (ht : ∀ z : L, z ^ k = 1 → ∃ a : RatFunc K, algebraMap (RatFunc K) L a = z)
    (hpow : v ^ N = algebraMap (RatFunc K) L c * u ^ k) :
    d ≤ q.natDegree := by
  have h0 : (den r).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_den]
    exact prod_ne_zero_iff.mpr fun i _ => by simpa using hn i
  have h := degree_bound (law_irreducible hd hr hn hb) (law_support r b h0) hu hun hq hv hc ht hpow
  rwa [law_degree, dense_period (law_support r b h1), mul_one] at h

end GroupDegree
