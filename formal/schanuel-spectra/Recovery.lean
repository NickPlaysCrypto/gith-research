import Directional

/-!
# Recover the translated coefficients in each direction

The coefficient field F and ambient field L carry compatible derivations.
First prove that the only relations are multiples of the irreducible equation.
Differentiating a scalar-normalized relation at two stationary coordinates
then annihilates all its coefficients. Finally move the origin to a root of
one coefficient, even if that root is multiple.
-/

noncomputable section

namespace Recovery

open Polynomial Differential Directional

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem relation_dvd {p r : F[X][X]} {z u : L}
    (hz : Transcendental F z) (hirr : Irreducible p) (hdeg : p.natDegree ≠ 0)
    (hp : atPair p z u = 0) (hr : atPair r z u = 0) : p ∣ r := by
  let K := FractionRing F[X]
  let ι := algebraMap F[X] K
  have hinj : Function.Injective (aeval (R := F) z).toRingHom :=
    transcendental_iff_injective.mp hz
  let φ : K →+* L := IsFractionRing.lift hinj
  let e := eval₂RingHom φ u
  have he (t : F[X][X]) : e (t.map ι) = atPair t z u := by
    change eval₂ φ u (t.map ι) = _
    have hi : φ.comp ι = (aeval (R := F) z).toRingHom :=
      RingHom.ext fun x => IsFractionRing.lift_algebraMap hinj x
    rw [eval₂_map, hi]
    rfl
  have hpr := hirr.isPrimitive hdeg
  have hi : Irreducible (p.map ι) :=
    hpr.irreducible_iff_irreducible_map_fraction_map.mp hirr
  apply (hpr.dvd_iff_fraction_map_dvd_fraction_map K).mpr
  by_contra hn
  obtain ⟨a, b, hab⟩ := hi.coprime_iff_not_dvd.mpr hn
  have heq := congrArg e hab
  rw [map_add, map_mul, map_mul, he, he, hp, hr, mul_zero, mul_zero,
    zero_add, map_one] at heq
  exact zero_ne_one heq

variable [Differential F]

def coeffD (p : F[X][X]) : F[X][X] :=
  letI : Differential F[X] := ⟨Differential.mapCoeffs⟩
  Differential.mapCoeffs p

theorem coeffD_row (p : F[X][X]) (i : ℕ) :
    (coeffD p).coeff i = Differential.mapCoeffs (p.coeff i) := rfl

theorem degree_coeffD (p : F[X][X]) : (coeffD p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeffD_row, coeff_eq_zero_of_natDegree_lt hi, map_zero]

theorem degree_row (p : F[X]) : (Differential.mapCoeffs p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hi, map_zero]

theorem normalized {p : F[X][X]} {i j : ℕ} (hn : (p.coeff i).coeff j = 1)
    (hdiv : p ∣ coeffD p) : coeffD p = 0 := by
  obtain ⟨q, hq⟩ := hdiv
  have hi : p.coeff i ≠ 0 := by intro h; simp [h] at hn
  have hp : p ≠ 0 := by intro h; simp [h] at hi
  by_contra hd
  have hne : q ≠ 0 := fun h => hd (by rw [hq, h, mul_zero])
  have hle := degree_coeffD p
  rw [hq, natDegree_mul hp hne] at hle
  have hc := eq_C_of_natDegree_eq_zero (p := q) (by omega)
  have hb : q.coeff 0 ≠ 0 := fun h => hne (hc.trans (by rw [h, map_zero]))
  rw [hc] at hq
  have hr := congrArg (fun f : F[X][X] => f.coeff i) hq
  change (coeffD p).coeff i = (p * C (q.coeff 0)).coeff i at hr
  rw [coeffD_row, coeff_mul_C] at hr
  have hdeg := degree_row (p.coeff i)
  rw [hr, natDegree_mul hi hb] at hdeg
  have hconst := eq_C_of_natDegree_eq_zero (p := q.coeff 0) (by omega)
  rw [hconst] at hr
  have hf := congrArg (fun t : F[X] => t.coeff j) hr
  simp only [coeff_mapCoeffs, coeff_mul_C, hn, Derivation.map_one_eq_zero, one_mul] at hf
  exact hb (hconst.trans (by rw [← hf, map_zero]))

variable [Differential L] [DifferentialAlgebra F L]

theorem diff_pair (p : F[X][X]) {z u : L} (hz : z′ = 0) (hu : u′ = 0) :
    (atPair p z u)′ = atPair (coeffD p) z u := by
  let : Differential F[X] := ⟨Differential.mapCoeffs⟩
  let : Algebra F[X] L := (aeval (R := F) z).toAlgebra
  let : DifferentialAlgebra F[X] L := ⟨fun a => by
    change (aeval z a)′ = aeval z (Differential.mapCoeffs a)
    rw [deriv_aeval_eq, hz, mul_zero, add_zero]⟩
  change (aeval u p)′ = aeval u (Differential.mapCoeffs p)
  rw [deriv_aeval_eq, hu, mul_zero, add_zero]

theorem stationary_curve {p : F[X][X]} {z u : L} {i j : ℕ}
    (hz : Transcendental F z) (hirr : Irreducible p) (hdeg : p.natDegree ≠ 0)
    (hp : atPair p z u = 0) (hn : (p.coeff i).coeff j = 1)
    (hZ : z′ = 0) (hU : u′ = 0) : coeffD p = 0 := by
  apply normalized hn
  apply relation_dvd hz hirr hdeg hp
  rw [← diff_pair p hZ hU, hp, map_zero]


variable [CharZero F]

theorem frozen_root {p : F[X]} {a : F} (hp : p ≠ 0)
    (hD : Differential.mapCoeffs p = 0) (ha : aeval a p = 0) : a′ = 0 := by
  induction n : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hn : p.natDegree ≠ 0 := by
      intro he
      have h0 := eq_C_of_natDegree_eq_zero he
      rw [h0, aeval_C, Algebra.algebraMap_self_apply] at ha
      exact hp (h0.trans (by rw [ha, map_zero]))
    have hd := deriv_aeval_eq a p
    rw [ha, map_zero, hD, map_zero, zero_add] at hd
    rcases mul_eq_zero.mp hd.symm with h | h
    · have ht := natDegree_derivative_lt hn
      apply ih _ (ht.trans_eq n) (derivative_eq_zero.not.mpr hn) _ h rfl
      ext j
      have hc := congrArg (fun t : F[X] => t.coeff (j+1)) hD
      simp only [coeff_mapCoeffs, coeff_zero] at hc
      simp [coeff_derivative, Derivation.leibniz, hc]
    · exact h

omit [CharZero F] in
theorem shifted_row {p : F[X]} {a b : F} (hD : Differential.mapCoeffs p = 0)
    (ha : a′ = 0) (hb : b′ = 0) (i : ℕ) :
    Differential.mapCoeffs (p.comp (X + C a) * C (b ^ i)) = 0 := by
  have he (j : ℕ) : (p.coeff j)′ = 0 := by
    have hc := congrArg (fun t : F[X] => t.coeff j) hD
    simpa only [coeff_mapCoeffs, coeff_zero] using hc
  have hcomp : Differential.mapCoeffs (p.comp (X + C a)) = 0 := by
    rw [comp_eq_sum_left, Polynomial.sum_def, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Derivation.leibniz, Derivation.leibniz_pow, he, ha]
  simp [Derivation.leibniz, Derivation.leibniz_pow, hb, hcomp]

omit [Differential F] [Differential L] [DifferentialAlgebra F L] [CharZero F] in
theorem mul_trans {z : L} (hz : Transcendental F z) {q : F} (hq : q ≠ 0) :
    Transcendental F (algebraMap F L q * z) := by
  intro h
  have he : algebraMap F L q⁻¹ * (algebraMap F L q * z) = z := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
  exact hz (he ▸ (isAlgebraic_algebraMap (A := L) q⁻¹).mul h : IsAlgebraic F z)

/-- Once w=qz is the dependent call, all rows of the translated equation
are stationary in every direction annihilating the normalized call.
Here p is the scalar-normalized equation at z, u is exp(z), v is exp(qz),
a is a root of a row of p, and b is exp(a) in the ambient field L. -/
theorem recover_direction [CharZero L] {p G : F[X][X]} {z u v : L}
    {q a : F} {b : L} {i j r : ℕ} (hz : Transcendental F z)
    (hirr : Irreducible p) (hdeg : p.natDegree ≠ 0)
    (hp : atPair p z u = 0) (hn : (p.coeff i).coeff j = 1)
    (hu : u′ = u * z′)
    (hq : q ≠ 0) (hdq : q′ = 0) (hv : v ≠ 0)
    (hexp : v′ = v * (algebraMap F L q * z)′)
    (hG : G ≠ 0) (heq : atPair G (algebraMap F L q * z) v = 0)
    (hc : ∀ m n : ℕ, ((G.coeff m).coeff n)′ = 0)
    (hr : p.coeff r ≠ 0) (ha : aeval a (p.coeff r) = 0) (hb : b′ = b * (algebraMap F L a)′) :
    a′ = 0 ∧ ∀ l : ℕ,
      Differential.mapCoeffs (((p.coeff l).map (algebraMap F L)).comp
        (X + C (algebraMap F L a)) * C (b ^ l)) = 0 := by
  have hw := frozen_solution (mul_trans hz hq) hv hexp hG heq
    (fun m n => by rw [deriv_algebraMap, hc, map_zero])
  rw [Derivation.leibniz, deriv_algebraMap, hdq, map_zero, smul_zero,
    add_zero, smul_eq_mul] at hw
  have hZ := (mul_eq_zero.mp hw).resolve_left (by simpa using hq)
  have hU : u′ = 0 := by rw [hu, hZ, mul_zero]
  have hd := stationary_curve hz hirr hdeg hp hn hZ hU
  have hh (k : ℕ) : Differential.mapCoeffs (p.coeff k) = 0 := by
    rw [← coeffD_row, hd, coeff_zero]
  have hA := frozen_root hr (hh r) ha
  have haL : (algebraMap F L a)′ = 0 := by rw [deriv_algebraMap, hA, map_zero]
  refine ⟨hA, fun l => shifted_row ?_ haL (by rw [hb, haL, mul_zero]) l⟩
  ext k
  have hk := congrArg (fun t : F[X] => t.coeff k) (hh l)
  simp only [coeff_mapCoeffs, coeff_zero] at hk
  rw [coeff_mapCoeffs, coeff_map, deriv_algebraMap, hk, map_zero, coeff_zero]

end Recovery
