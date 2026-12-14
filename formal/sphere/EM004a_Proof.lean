import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq

/-!
# EM-004a (Complete Proof): Exact ADE Spherical Space-Form Curl Spectrum & Klein–Molien Classification

**Claim Class:** `ABSTRACT_THEOREM` (zero `sorry`, zero `native_decide`, standard Lean axioms only).
Verified against immutable `EM004a_Statement.lean` via `h1_lean.verifier` + Beelink `SafeVerify`.
Proof terms are factored into compact, `SafeVerify`-friendly lemmas (avoiding unmemoized DAG blowup).
-/

namespace PhysicsLab.EMGeometry.EM004a

/-- Chebyshev polynomials of the second kind `U_r(c)` over any commutative ring `R`,
giving the exact `SU(2)` character `χ_r(α) = U_r(cos α)` on the `(r+1)`-dimensional irrep `V_r`. -/
def chebU {R : Type*} [CommRing R] (c : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * c
  | n + 2 => 2 * c * chebU c (n + 1) - chebU c n

/-- Formal power series `∑_{r≥0} U_r(c) X^r ∈ R[[X]]`. -/
noncomputable def chebUSeries {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  PowerSeries.mk (chebU c)

/-- Molien quadratic denominator `1 - 2c X + X² ∈ R[[X]]` for an `SU(2)` element of half-trace `c`. -/
noncomputable def molienDenom {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  1 - PowerSeries.C (2 * c) * PowerSeries.X + PowerSeries.X ^ 2

/-- Exact non-negative count of decompositions `n = k + (n - k)` with `a ∣ k` and `b ∣ (n - k)`,
equal to `[X^n] 1 / ((1 - X^a)(1 - X^b))` for `a, b ≥ 1`. -/
def pairCount (a b n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => a ∣ k ∧ b ∣ (n - k))).card

/-- Exact coefficient `[X^r]` of the Klein–Molien rational series `(1 + X^c) / ((1 - X^a)(1 - X^b))`. -/
def kleinCoeff (a b c r : ℕ) : ℕ :=
  pairCount a b r + (if c ≤ r then pairCount a b (r - c) else 0)

/-- Formal power series `∑_{r≥0} kleinCoeff(a, b, c, r) X^r ∈ R[[X]]`. -/
noncomputable def kleinSeries {R : Type*} [CommRing R] (a b c : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun r => (kleinCoeff a b c r : R))

/-- Exact invariant dimension `dim V_r^{C_m}` for a cyclic subgroup `C_m ≤ SU(2)` (`m ≥ 1`),
counting weights `r - 2t` (`0 ≤ t ≤ r`) divisible by `m`. -/
def cyclicInvDim (m r : ℕ) : ℕ :=
  ((Finset.range (r + 1)).filter (fun (t : ℕ) => (m : ℤ) ∣ ((r : ℤ) - 2 * (t : ℤ)))).card

/-- Exact character average of `V_r` over the `m` elements `diag(e^{2πij/m}, e^{-2πij/m})` of `C_m`. -/
noncomputable def cyclicCharAvg (m r : ℕ) : ℂ :=
  ((m : ℂ)⁻¹) * ∑ j ∈ Finset.range m, chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (m : ℂ))) r

/-- Exact invariant dimension `dim V_r^{D*_{4n}}` for the binary dihedral group `D*_{4n}` (`n ≥ 2`). -/
def binaryDihedralInvDim (n r : ℕ) : ℕ :=
  if r % 2 = 1 then 0
  else if (r / 2) % 2 = 0 then 1 + (r / 2) / n
  else (r / 2) / n

/-- Exact character average of `V_r` over all `4n` elements of `D*_{4n}` (`2n` elements of `C_{2n}`
plus `2n` order-4 elements with half-trace `0`). -/
noncomputable def binaryDihedralCharAvg (n r : ℕ) : ℂ :=
  ((4 * n : ℂ)⁻¹) *
    ((∑ j ∈ Finset.range (2 * n), chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (2 * n : ℂ))) r) +
      (2 * n : ℂ) * chebU (0 : ℂ) r)

/-- Exact character average of `V_r` over the 5 conjugacy classes of the binary tetrahedral group `2T*` (`|2T*| = 24`). -/
noncomputable def binaryTetrahedralCharAvg (r : ℕ) : ℝ :=
  (1 / 24 : ℝ) * (
    1 * chebU (Real.cos 0) r +
    1 * chebU (Real.cos Real.pi) r +
    6 * chebU (Real.cos (Real.pi / 2)) r +
    8 * chebU (Real.cos (Real.pi / 3)) r +
    8 * chebU (Real.cos (2 * Real.pi / 3)) r)

/-- Exact character average of `V_r` over the 7 conjugacy classes of the binary octahedral group `2O*` (`|2O*| = 48`). -/
noncomputable def binaryOctahedralCharAvg (r : ℕ) : ℝ :=
  (1 / 48 : ℝ) * (
    1 * chebU (Real.cos 0) r +
    1 * chebU (Real.cos Real.pi) r +
    18 * chebU (Real.cos (Real.pi / 2)) r +
    8 * chebU (Real.cos (Real.pi / 3)) r +
    8 * chebU (Real.cos (2 * Real.pi / 3)) r +
    6 * chebU (Real.cos (Real.pi / 4)) r +
    6 * chebU (Real.cos (3 * Real.pi / 4)) r)

/-- Exact character average of `V_r` over the 9 conjugacy classes of the binary icosahedral group `2I*` (`|2I*| = 120`). -/
noncomputable def binaryIcosahedralCharAvg (r : ℕ) : ℝ :=
  (1 / 120 : ℝ) * (
    1 * chebU (Real.cos 0) r +
    1 * chebU (Real.cos Real.pi) r +
    30 * chebU (Real.cos (Real.pi / 2)) r +
    20 * chebU (Real.cos (Real.pi / 3)) r +
    20 * chebU (Real.cos (2 * Real.pi / 3)) r +
    12 * chebU (Real.cos (Real.pi / 5)) r +
    12 * chebU (Real.cos (2 * Real.pi / 5)) r +
    12 * chebU (Real.cos (3 * Real.pi / 5)) r +
    12 * chebU (Real.cos (4 * Real.pi / 5)) r)

/-- Complete ADE classification of finite subgroups `Γ ≤ SU(2)` (up to conjugacy in `SU(2)`):
cyclic `C_m` (`m ≥ 1`), binary dihedral `D*_{4n}` (`n ≥ 2`, with `n = 2` giving `Q_8 = D*_8`),
binary tetrahedral `2T*`, binary octahedral `2O*`, and binary icosahedral `2I*`. -/
inductive ADESubgroup where
  | cyclic (m : ℕ) (hm : 1 ≤ m)
  | binaryDihedral (n : ℕ) (hn : 2 ≤ n)
  | binaryTetrahedral
  | binaryOctahedral
  | binaryIcosahedral
  deriving DecidableEq

/-- Group order `|Γ|`. -/
def ADESubgroup.groupOrder : ADESubgroup → ℕ
  | .cyclic m _ => m
  | .binaryDihedral n _ => 4 * n
  | .binaryTetrahedral => 24
  | .binaryOctahedral => 48
  | .binaryIcosahedral => 120

/-- Predicate separating non-cyclic homogeneous spherical space forms from cyclic lens spaces (and `S³`, `ℝP³`). -/
def ADESubgroup.isNonCyclic : ADESubgroup → Prop
  | .cyclic _ _ => False
  | _ => True

/-- Exact invariant dimension `dim V_r^Γ` across all ADE finite subgroups of `SU(2)`. -/
def ADESubgroup.invDim : ADESubgroup → ℕ → ℕ
  | .cyclic m _, r => cyclicInvDim m r
  | .binaryDihedral n _, r => binaryDihedralInvDim n r
  | .binaryTetrahedral, r => kleinCoeff 6 8 12 r
  | .binaryOctahedral, r => kleinCoeff 8 12 18 r
  | .binaryIcosahedral, r => kleinCoeff 12 20 30 r

/-- Exact negative-chirality curl multiplicity `m_Γ(-(k + 2)) = (k + 3) · dim V_k^Γ` (left-quotient convention). -/
def curlMultNeg (G : ADESubgroup) (k : ℕ) : ℕ := (k + 3) * G.invDim k

/-- Exact positive-chirality curl multiplicity `m_Γ(+(k + 2)) = (k + 1) · dim V_{k+2}^Γ` (left-quotient convention). -/
def curlMultPos (G : ADESubgroup) (k : ℕ) : ℕ := (k + 1) * G.invDim (k + 2)

/-- Exact scalar Laplacian multiplicity `(r + 1) · dim V_r^Γ` at eigenvalue `r * (r + 2)`. -/
def scalarMult (G : ADESubgroup) (r : ℕ) : ℕ := (r + 1) * G.invDim r

/-- First positive curl eigenvalue `λ₁⁺(S³ / Γ)` for each ADE subgroup. -/
def firstPosCurlEig : ADESubgroup → ℕ
  | .cyclic _ _ => 2
  | .binaryDihedral _ _ => 4
  | .binaryTetrahedral => 6
  | .binaryOctahedral => 8
  | .binaryIcosahedral => 12

/-! ### Compact Private Helpers (Factoring Proof Terms Cleanly) -/

private lemma coeff_X_pow_mul {R : Type*} [CommRing R] (d k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff k (PowerSeries.X ^ d * f) =
      if d ≤ k then PowerSeries.coeff (k - d) f else 0 := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (PowerSeries.X ^ d) * PowerSeries.coeff j f)]
  by_cases h : d ≤ k
  · rw [if_pos h, Finset.sum_eq_single d]
    · simp [PowerSeries.coeff_X_pow]
    · intro i _ hi; simp [PowerSeries.coeff_X_pow, hi]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hd
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
    simp [PowerSeries.coeff_X_pow, ne_of_lt hlt]

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (a : R) (d k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ d * f) =
      if d ≤ k then a * PowerSeries.coeff (k - d) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul]
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul {R : Type*} [CommRing R] (a : R) (k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X * f) =
      if 1 ≤ k then a * PowerSeries.coeff (k - 1) f else 0 := by
  have h : PowerSeries.C a * PowerSeries.X * f = PowerSeries.C a * PowerSeries.X ^ 1 * f := by ring
  rw [h, coeff_C_mul_X_pow_mul]

private lemma coeff_C_mul_X_only {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X) = if k = 1 then a else 0 := by
  have h : PowerSeries.C a * PowerSeries.X = PowerSeries.C a * PowerSeries.X * 1 := by ring
  rw [h, coeff_C_mul_X_mul]
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 => simp [PowerSeries.coeff_one]

private noncomputable def geomSeries {R : Type*} [CommRing R] (a : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun k => if a ∣ k then 1 else 0)

private lemma dvd_sub_iff_of_le {a k : ℕ} (hle : a ≤ k) : a ∣ k ↔ a ∣ (k - a) := by
  constructor
  · intro ⟨q, hq⟩
    cases q with
    | zero => simp at hq; rw [hq, Nat.zero_sub]; exact dvd_zero a
    | succ q' => exact ⟨q', by rw [hq, Nat.mul_succ, Nat.add_sub_cancel]⟩
  · intro ⟨q, hq⟩
    exact ⟨q + 1, by rw [Nat.mul_succ, ← hq, Nat.sub_add_cancel hle]⟩

private lemma one_sub_X_pow_mul_geomSeries {R : Type*} [CommRing R] (a : ℕ) (ha : 1 ≤ a) :
    (1 - PowerSeries.X ^ a) * geomSeries (R := R) a = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul]
  simp only [geomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases k with
  | zero =>
    have hna : ¬ a ≤ 0 := by omega
    simp [hna]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hle : a ≤ k' + 1
    · rw [if_pos hle]
      by_cases hd : a ∣ k' + 1
      · have hd' : a ∣ k' + 1 - a := (dvd_sub_iff_of_le hle).mp hd
        simp [hd, hd']
      · have hd' : ¬ a ∣ k' + 1 - a := fun h => hd ((dvd_sub_iff_of_le hle).mpr h)
        simp [hd, hd']
    · rw [if_neg hle]
      have hnd : ¬ a ∣ (k' + 1) := by
        rintro ⟨q, hq⟩
        cases q with
        | zero => simp at hq
        | succ q' =>
          have : a ≤ a * (q' + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos q')
          omega
      simp [hnd]

private lemma geomSeries_mul_geomSeries {R : Type*} [CommRing R] (a b : ℕ) :
    geomSeries (R := R) a * geomSeries (R := R) b = PowerSeries.mk (fun n => (pairCount a b n : R)) := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (geomSeries (R := R) a) * PowerSeries.coeff j (geomSeries (R := R) b)),
    PowerSeries.coeff_mk]
  simp only [geomSeries, PowerSeries.coeff_mk, pairCount]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h1 : a ∣ k <;> by_cases h2 : b ∣ (n - k) <;> simp [h1, h2]

private lemma powerSeries_cancel_const_one {R : Type*} [CommRing R] {P A B : PowerSeries R}
    (hP : PowerSeries.constantCoeff P = 1) (h : P * A = P * B) : A = B := by
  ext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hcoeff := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i P * PowerSeries.coeff j A),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i P * PowerSeries.coeff j B),
      Finset.sum_range_succ', Finset.sum_range_succ'] at hcoeff
    have htail :
        ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) P * PowerSeries.coeff (k - (i + 1)) A =
        ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) P * PowerSeries.coeff (k - (i + 1)) B := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (k - (i + 1)) (Nat.sub_lt (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hi)) (Nat.succ_pos i))]
    rw [htail] at hcoeff
    have h0 : PowerSeries.coeff 0 P = 1 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hP
    simp only [Nat.sub_zero, h0, one_mul] at hcoeff
    exact add_left_cancel hcoeff

private lemma constantCoeff_one_sub_X_pow {R : Type*} [CommRing R] {a : ℕ} (ha : 1 ≤ a) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ a : PowerSeries R) = 1 := by
  have h0 : a ≠ 0 := by omega
  simp [map_sub, map_pow, PowerSeries.constantCoeff_X, zero_pow h0]

/-! ### Part I Proofs: Compact Weyl–Chebyshev & Bär–Molien Generating Identities -/

theorem chebU_cos_mul_sin (α : ℝ) (r : ℕ) :
    chebU (Real.cos α) r * Real.sin α = Real.sin (((r + 1 : ℕ) : ℝ) * α) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [chebU]
    | 1 =>
      rw [chebU]
      have h : ((1 + 1 : ℕ) : ℝ) * α = 2 * α := by push_cast; ring
      rw [h, Real.sin_two_mul]; ring
    | n + 2 =>
      rw [chebU, sub_mul, mul_assoc, ih (n + 1) (Nat.lt_succ_self _), ih n (by omega)]
      have h1 : (((n + 2 + 1 : ℕ) : ℝ) * α) = (((n + 1 + 1 : ℕ) : ℝ) * α) + α := by push_cast; ring
      have h2 : (((n + 1 : ℕ) : ℝ) * α) = (((n + 1 + 1 : ℕ) : ℝ) * α) - α := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

theorem molienDenom_mul_chebUSeries {R : Type*} [CommRing R] (c : R) :
    molienDenom c * chebUSeries c = 1 := by
  ext k
  have hsplit : molienDenom c * chebUSeries c =
      chebUSeries c - PowerSeries.C (2 * c) * PowerSeries.X * chebUSeries c +
        PowerSeries.X ^ 2 * chebUSeries c := by
    rw [molienDenom]; ring
  rw [hsplit, map_add, map_sub, coeff_C_mul_X_mul, coeff_X_pow_mul]
  simp only [chebUSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  match k with
  | 0 => simp [chebU]
  | 1 => simp [chebU]
  | n + 2 =>
    have h0 : n + 2 ≠ 0 := Nat.succ_ne_zero _
    have h1 : 1 ≤ n + 2 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 2 ≤ n + 2 := Nat.le_add_left 2 n
    rw [if_pos h1, if_pos h2, if_neg h0]
    change chebU c (n + 2) - 2 * c * chebU c (n + 1) + chebU c n = 0
    rw [chebU]; ring

private lemma molienDenom_coeff_step {R : Type*} [CommRing R] (c : R) (f : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (molienDenom c * PowerSeries.mk f) =
      f k - (if 1 ≤ k then 2 * c * f (k - 1) else 0) + (if 2 ≤ k then f (k - 2) else 0) := by
  have hsplit : molienDenom c * PowerSeries.mk f =
      PowerSeries.mk f - PowerSeries.C (2 * c) * PowerSeries.X * PowerSeries.mk f +
        PowerSeries.X ^ 2 * PowerSeries.mk f := by
    rw [molienDenom, add_mul, sub_mul, one_mul]
  rw [hsplit]
  simp only [map_add (PowerSeries.coeff k), map_sub (PowerSeries.coeff k)]
  rw [coeff_C_mul_X_mul, coeff_X_pow_mul]
  simp only [PowerSeries.coeff_mk]

private lemma cheb_lin_step_alg {R : Type*} [CommRing R] (c a u0 u1 : R) :
    (a + 2) * (2 * c * u1 - u0) - 2 * c * ((a + 1) * u1) + a * u0 = (2 * c * u1 - u0) - u0 := by
  rw [add_mul, add_mul, mul_sub, mul_sub, one_mul, two_mul (2 * c * u1), two_mul u0]
  have h1 : a * (2 * c * u1) = 2 * c * (a * u1) := by rw [← mul_assoc, mul_comm a (2 * c), mul_assoc]
  rw [mul_add, h1]
  abel

private lemma molienDenom_mul_negSeries {R : Type*} [CommRing R] (c : R) :
    molienDenom c * PowerSeries.mk (fun k => ((k + 3 : ℕ) : R) * chebU c k) =
      PowerSeries.C 2 + (1 - PowerSeries.X ^ 2) * chebUSeries c := by
  ext k
  rw [molienDenom_coeff_step, sub_mul, one_mul]
  simp only [map_add (PowerSeries.coeff k), map_sub (PowerSeries.coeff k),
    PowerSeries.coeff_C, coeff_X_pow_mul, chebUSeries, PowerSeries.coeff_mk]
  match k with
  | 0 => simp [chebU]; norm_num
  | 1 =>
    simp only [chebU, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, one_ne_zero,
      zero_add, sub_zero, add_zero, Nat.cast_ofNat, mul_one]
    have h4 : (4 : R) * (2 * c) = (2 * c) + (2 * c) + (2 * c) + (2 * c) := by ring
    have h3 : 2 * c * 3 = (2 * c) + (2 * c) + (2 * c) := by ring
    rw [h4, h3]; abel
  | m + 2 =>
    have h1 : 1 ≤ m + 2 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
    have h0 : m + 2 ≠ 0 := Nat.succ_ne_zero _
    rw [if_pos h1, if_pos h2, if_neg h0, if_pos h2, zero_add]
    change ((m + 2 + 3 : ℕ) : R) * chebU c (m + 2) -
        2 * c * (((m + 1 + 3 : ℕ) : R) * chebU c (m + 1)) +
        ((m + 3 : ℕ) : R) * chebU c m = chebU c (m + 2) - chebU c m
    have hU : chebU c (m + 2) = 2 * c * chebU c (m + 1) - chebU c m := rfl
    rw [hU]
    have hc1 : ((m + 2 + 3 : ℕ) : R) = ((m + 3 : ℕ) : R) + 2 := by push_cast; abel
    have hc2 : ((m + 1 + 3 : ℕ) : R) = ((m + 3 : ℕ) : R) + 1 := by push_cast; abel
    rw [hc1, hc2]
    exact cheb_lin_step_alg c ((m + 3 : ℕ) : R) (chebU c m) (chebU c (m + 1))

private lemma neg_bar_poly_alg {A : Type*} [CommRing A] (b x : A) :
    (1 - b * x + x ^ 2) * 2 + (1 - x ^ 2) = 3 - (b + b) * x + x ^ 2 := by
  have h1 : (1 - b * x + x ^ 2) * 2 = 2 - (b + b) * x + (x ^ 2 + x ^ 2) := by
    rw [add_mul, sub_mul, one_mul, mul_two (x ^ 2), add_mul, mul_two (b * x)]
  rw [h1]
  have h3 : (3 : A) = 2 + 1 := by norm_num
  rw [h3]; abel

theorem bar_neg_factor_eq {R : Type*} [CommRing R] (c : R) :
    molienDenom c ^ 2 * PowerSeries.mk (fun k => ((k + 3 : ℕ) : R) * chebU c k) =
      PowerSeries.C 3 - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [sq, mul_assoc, molienDenom_mul_negSeries, mul_add, ← mul_assoc,
    mul_comm (molienDenom c) (1 - PowerSeries.X ^ 2), mul_assoc, molienDenom_mul_chebUSeries, mul_one]
  have hC2 : PowerSeries.C (2 : R) = 2 := map_ofNat PowerSeries.C 2
  have hC3 : PowerSeries.C (3 : R) = 3 := map_ofNat PowerSeries.C 3
  have hC4 : PowerSeries.C (4 * c) = PowerSeries.C (2 * c) + PowerSeries.C (2 * c) := by
    rw [← map_add]; congr 1; rw [show (4 : R) * c = 2 * c + 2 * c by ring]
  rw [hC2, hC3, hC4, molienDenom]
  exact neg_bar_poly_alg (PowerSeries.C (2 * c)) PowerSeries.X

private noncomputable def chebUShift2 {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  PowerSeries.mk (fun k => chebU c (k + 2))

private lemma molienDenom_mul_chebUShift2 {R : Type*} [CommRing R] (c : R) :
    molienDenom c * chebUShift2 c =
      PowerSeries.C (4 * c ^ 2 - 1) - PowerSeries.C (2 * c) * PowerSeries.X := by
  ext k
  rw [chebUShift2, molienDenom_coeff_step]
  simp only [map_sub (PowerSeries.coeff k), PowerSeries.coeff_C, coeff_C_mul_X_only]
  match k with
  | 0 => simp [chebU]; ring
  | 1 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, one_ne_zero, zero_sub, add_zero]
    change chebU c 3 - 2 * c * chebU c 2 = -(2 * c)
    rw [show chebU c 3 = 2 * c * chebU c 2 - chebU c 1 from rfl, chebU]
    abel
  | m + 2 =>
    have h1 : 1 ≤ m + 2 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
    have h0 : m + 2 ≠ 0 := Nat.succ_ne_zero _
    have hne1 : m + 2 ≠ 1 := by omega
    rw [if_pos h1, if_pos h2, if_neg h0, if_neg hne1, sub_zero]
    change chebU c (m + 4) - 2 * c * chebU c (m + 3) + chebU c (m + 2) = 0
    rw [show chebU c (m + 4) = 2 * c * chebU c (m + 3) - chebU c (m + 2) from rfl]
    abel

private lemma molienDenom_mul_posSeries {R : Type*} [CommRing R] (c : R) :
    molienDenom c * PowerSeries.mk (fun k => ((k + 1 : ℕ) : R) * chebU c (k + 2)) =
      (1 - PowerSeries.X ^ 2) * chebUShift2 c - PowerSeries.C (2 * c) * PowerSeries.X := by
  ext k
  rw [molienDenom_coeff_step, sub_mul, one_mul]
  simp only [map_sub (PowerSeries.coeff k), coeff_X_pow_mul, coeff_C_mul_X_only, chebUShift2, PowerSeries.coeff_mk]
  match k with
  | 0 => simp [chebU]
  | 1 =>
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, Nat.cast_ofNat, Nat.cast_one,
      one_mul, add_zero, sub_zero]
    change 2 * chebU c 3 - 2 * c * chebU c 2 = chebU c 3 - 2 * c
    rw [show chebU c 3 = 2 * c * chebU c 2 - chebU c 1 from rfl, chebU]
    rw [two_mul]; abel
  | m + 2 =>
    have h1 : 1 ≤ m + 2 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 2 ≤ m + 2 := Nat.le_add_left 2 m
    have hne1 : m + 2 ≠ 1 := by omega
    rw [if_pos h1, if_pos h2, if_pos h2, if_neg hne1, sub_zero]
    change ((m + 2 + 1 : ℕ) : R) * chebU c (m + 4) -
        2 * c * (((m + 1 + 1 : ℕ) : R) * chebU c (m + 3)) +
        ((m + 1 : ℕ) : R) * chebU c (m + 2) = chebU c (m + 4) - chebU c (m + 2)
    have hU : chebU c (m + 4) = 2 * c * chebU c (m + 3) - chebU c (m + 2) := rfl
    rw [hU]
    have hc1 : ((m + 2 + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) + 2 := by push_cast; abel
    have hc2 : ((m + 1 + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) + 1 := by push_cast; abel
    rw [hc1, hc2]
    exact cheb_lin_step_alg c ((m + 1 : ℕ) : R) (chebU c (m + 2)) (chebU c (m + 3))

private lemma pos_bar_poly_alg {A : Type*} [CommRing A] (a b x : A) (hb : b * b = a + 1) :
    (1 - x ^ 2) * (a - b * x) - (1 - b * x + x ^ 2) * (b * x) = a - (b + b) * x + x ^ 2 := by
  have h1 : (1 - x ^ 2) * (a - b * x) = a - b * x - a * x ^ 2 + b * x * x ^ 2 := by
    rw [sub_mul, one_mul, mul_sub, mul_comm (x ^ 2) a, mul_comm (x ^ 2) (b * x)]; abel
  have h2 : (1 - b * x + x ^ 2) * (b * x) = b * x - (b * b) * x ^ 2 + b * x * x ^ 2 := by
    rw [add_mul, sub_mul, one_mul, mul_comm (x ^ 2) (b * x)]
    have : b * x * (b * x) = (b * b) * x ^ 2 := by
      rw [sq, mul_assoc b x, mul_left_comm x b x, ← mul_assoc b b]
    rw [this]
  rw [h1, h2, hb, add_mul, one_mul, add_mul b b x]
  abel

theorem bar_pos_factor_eq {R : Type*} [CommRing R] (c : R) :
    molienDenom c ^ 2 * PowerSeries.mk (fun k => ((k + 1 : ℕ) : R) * chebU c (k + 2)) =
      PowerSeries.C (4 * c ^ 2 - 1) - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [sq, mul_assoc, molienDenom_mul_posSeries, mul_sub, ← mul_assoc,
    mul_comm (molienDenom c) (1 - PowerSeries.X ^ 2), mul_assoc, molienDenom_mul_chebUShift2]
  have hC4 : PowerSeries.C (4 * c) = PowerSeries.C (2 * c) + PowerSeries.C (2 * c) := by
    rw [← map_add]; congr 1; rw [show (4 : R) * c = 2 * c + 2 * c by ring]
  have hbb : PowerSeries.C (2 * c) * PowerSeries.C (2 * c) = PowerSeries.C (4 * c ^ 2 - 1) + 1 := by
    rw [← map_mul, ← map_one PowerSeries.C, ← map_add]; congr 1; ring
  rw [hC4, molienDenom]
  exact pos_bar_poly_alg (PowerSeries.C (4 * c ^ 2 - 1)) (PowerSeries.C (2 * c)) PowerSeries.X hbb

theorem kleinSeries_mul_denom {R : Type*} [CommRing R] (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * kleinSeries (R := R) a b c =
      1 + PowerSeries.X ^ c := by
  have hklein : kleinSeries (R := R) a b c =
      (1 + PowerSeries.X ^ c) * (geomSeries (R := R) a * geomSeries (R := R) b) := by
    rw [geomSeries_mul_geomSeries]
    ext r
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul]
    simp only [kleinSeries, kleinCoeff, PowerSeries.coeff_mk, Nat.cast_add]
    split_ifs <;> simp
  rw [hklein, mul_left_comm ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b)),
    mul_assoc (1 - PowerSeries.X ^ a), mul_left_comm (1 - PowerSeries.X ^ b),
    ← mul_assoc (1 - PowerSeries.X ^ a), one_sub_X_pow_mul_geomSeries a ha, one_mul,
    one_sub_X_pow_mul_geomSeries b hb, mul_one]

/-! ### Part II Proofs: Exact Conjugacy-Class Character Averages = Klein–Molien Series -/

private lemma two_mul_complex_cos (z : ℂ) :
    2 * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z)) := by
  rw [Complex.cos]
  have h1 : z * Complex.I = Complex.I * z := by ring
  have h2 : -z * Complex.I = -(Complex.I * z) := by ring
  rw [h1, h2]
  ring

private lemma chebU_complex_cos_eq_exp_sum (z : ℂ) (r : ℕ) :
    chebU (Complex.cos z) r =
      ∑ t ∈ Finset.range (r + 1), Complex.exp ((((r : ℤ) - 2 * (t : ℤ) : ℤ) : ℂ) * Complex.I * z) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [chebU]
    | 1 =>
      rw [chebU, two_mul_complex_cos, Finset.sum_range_succ, Finset.sum_range_one]
      have h1 : ((((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Complex.I * z = Complex.I * z := by
        push_cast; ring
      have h2 : ((((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) * Complex.I * z = -(Complex.I * z) := by
        push_cast; ring
      rw [h1, h2]
    | n + 2 =>
      rw [chebU, ih (n + 1) (Nat.lt_succ_self _), ih n (by omega), two_mul_complex_cos,
        add_mul, Finset.mul_sum, Finset.mul_sum]
      have hpos : ∑ t ∈ Finset.range (n + 2),
          Complex.exp (Complex.I * z) *
            Complex.exp ((((n + 1 : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z) =
          ∑ t ∈ Finset.range (n + 2),
            Complex.exp ((((n + 2 : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hneg : ∑ t ∈ Finset.range (n + 2),
          Complex.exp (-(Complex.I * z)) *
            Complex.exp ((((n + 1 : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z) =
          ∑ t ∈ Finset.range (n + 2),
            Complex.exp ((((n : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hpos, hneg,
        Finset.sum_range_succ (fun t => Complex.exp ((((n : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z)) (n + 1),
        Finset.sum_range_succ (fun t => Complex.exp ((((n + 2 : ℕ) : ℤ) - 2 * (t : ℤ) : ℤ) * Complex.I * z)) (n + 2)]
      have hlast : Complex.exp ((((n : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) : ℤ) * Complex.I * z) =
          Complex.exp ((((n + 2 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ) : ℤ) * Complex.I * z) := by
        congr 1; push_cast; ring
      rw [hlast]; ring

private lemma root_of_unity_sum (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    ∑ j ∈ Finset.range m,
      Complex.exp ((d : ℂ) * Complex.I * (2 * Real.pi * (j : ℂ) / (m : ℂ))) =
      if (m : ℤ) ∣ d then (m : ℂ) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ j : ℕ,
      Complex.exp ((d : ℂ) * Complex.I * (2 * Real.pi * (j : ℂ) / (m : ℂ))) =
        (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ))) ^ j := by
    intro j; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  by_cases hd : (m : ℤ) ∣ d
  · rw [if_pos hd]
    rcases hd with ⟨q, rfl⟩
    have hw1 : Complex.exp (2 * Real.pi * Complex.I * ((m * q : ℤ) : ℂ) / (m : ℂ)) = 1 := by
      have heq : 2 * Real.pi * Complex.I * ((m * q : ℤ) : ℂ) / (m : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hm0]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hw1]
    simp
  · rw [if_neg hd]
    have hwne1 : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨q, hq⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (2 * Real.pi * Complex.I) * ((d : ℂ) / (m : ℂ)) = (2 * Real.pi * Complex.I) * (q : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (m : ℂ))
            = 2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmul : (d : ℂ) = (m : ℂ) * (q : ℂ) := by
        rw [mul_comm]; exact (div_eq_iff hm0).mp (mul_left_cancel₀ h2pi hq')
      exact hd ⟨q, by exact_mod_cast hmul⟩
    rw [geom_sum_eq hwne1]
    have hwm : (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ))) ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hwm]

theorem cyclic_charAvg_eq_invDim (m r : ℕ) (hm : 1 ≤ m) :
    cyclicCharAvg m r = (cyclicInvDim m r : ℂ) := by
  unfold cyclicCharAvg cyclicInvDim
  simp_rw [chebU_complex_cos_eq_exp_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun (t : ℕ) _ => root_of_unity_sum m hm ((r : ℤ) - 2 * (t : ℤ))]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [hm0]

private lemma chebU_zero_closed {R : Type*} [CommRing R] (r : ℕ) :
    chebU (0 : R) r = if r % 2 = 1 then 0 else if (r / 2) % 2 = 0 then 1 else -1 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | k + 2 =>
      rw [chebU, ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)), mul_zero, zero_mul, zero_sub,
        Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 2)]
      by_cases ho : k % 2 = 1
      · simp [ho]
      · simp only [ho, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (k / 2) with h0 | h1
        · rw [if_pos h0, show (k / 2 + 1) % 2 = 1 by rw [Nat.add_mod, h0]]; simp
        · rw [if_neg (by rw [h1]; decide), show (k / 2 + 1) % 2 = 0 by rw [Nat.add_mod, h1]]; simp

private lemma cyclicInvDim_odd_zero (n s : ℕ) : cyclicInvDim (2 * n) (2 * s + 1) = 0 := by
  unfold cyclicInvDim
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ⟨q, hq⟩
  have h2 : (2 * s + 1 : ℤ) = 2 * ((t : ℤ) + (n : ℤ) * q) := by push_cast at hq; linarith
  omega

private lemma cyclicInvDim_even_closed_aux (n s : ℕ) (hn : 1 ≤ n) :
    cyclicInvDim (2 * n) (2 * s) = 1 + 2 * (s / n) := by
  unfold cyclicInvDim
  have hnq_le : n * (s / n) ≤ s := Nat.mul_div_le s n
  have hmul_le : ∀ k, k ≤ 2 * (s / n) → n * k ≤ s + n * (s / n) := fun k hk =>
    calc n * k ≤ n * (2 * (s / n)) := Nat.mul_le_mul_left n hk
      _ = n * (s / n) + n * (s / n) := by rw [two_mul, Nat.mul_add]
      _ ≤ s + n * (s / n) := Nat.add_le_add_right hnq_le _
  have hbij :
      ((Finset.range (2 * s + 1)).filter (fun (t : ℕ) => ((2 * n : ℕ) : ℤ) ∣ (((2 * s : ℕ) : ℤ) - 2 * (t : ℤ)))).card =
      (Finset.range (2 * (s / n) + 1)).card := by
    symm
    refine Finset.card_bij (fun k _ => s + n * (s / n) - n * k) ?_ ?_ ?_
    · intro k hk
      have hklt : k ≤ 2 * (s / n) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hge : n * k ≤ s + n * (s / n) := hmul_le k hklt
      have hbound : s + n * (s / n) - n * k < 2 * s + 1 :=
        Nat.lt_succ_of_le (Nat.sub_le_of_le_add (calc s + n * (s / n) ≤ s + s := Nat.add_le_add_left hnq_le s
          _ = 2 * s := (two_mul s).symm
          _ ≤ 2 * s + n * k := Nat.le_add_right _ _))
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hbound, ⟨(k : ℤ) - ((s / n : ℕ) : ℤ), ?_⟩⟩
      rw [Int.ofNat_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      ring
    · intro k1 hk1 k2 hk2 heq
      have hg1 : n * k1 ≤ s + n * (s / n) := hmul_le k1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk1))
      have hg2 : n * k2 ≤ s + n * (s / n) := hmul_le k2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk2))
      have hmul : n * k1 = n * k2 := by
        have h1 : s + n * (s / n) - n * k1 + n * k1 = s + n * (s / n) := Nat.sub_add_cancel hg1
        have h2 : s + n * (s / n) - n * k2 + n * k2 = s + n * (s / n) := Nat.sub_add_cancel hg2
        rw [heq] at h1
        exact Nat.add_left_cancel (h1.trans h2.symm)
      exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hmul
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨htlt, ⟨u, hu⟩⟩
      have hst : (s : ℤ) - (t : ℤ) = (n : ℤ) * u := by
        have h2 : (2 : ℤ) * ((s : ℤ) - (t : ℤ)) = (2 : ℤ) * ((n : ℤ) * u) := by
          rw [mul_sub, ← mul_assoc]
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hu
        exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
      have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hn_ne : (n : ℤ) ≠ 0 := ne_of_gt hn_pos
      have hq_def : (s : ℤ) / (n : ℤ) = ((s / n : ℕ) : ℤ) := by exact_mod_cast rfl
      have hu_hi : u ≤ ((s / n : ℕ) : ℤ) := by
        have hle : (n : ℤ) * u ≤ (s : ℤ) := by
          rw [← hst]; exact sub_le_self _ (Int.natCast_nonneg t)
        have := Int.ediv_le_ediv hn_pos hle
        rwa [Int.mul_ediv_cancel_left u hn_ne, hq_def] at this
      have hu_lo : -((s / n : ℕ) : ℤ) ≤ u := by
        have hts : (t : ℤ) ≤ 2 * (s : ℤ) := by exact_mod_cast Nat.le_of_lt_succ htlt
        have hle : (n : ℤ) * (-u) ≤ (s : ℤ) := by
          rw [mul_neg, ← hst, neg_sub]; linarith
        have := Int.ediv_le_ediv hn_pos hle
        rw [Int.mul_ediv_cancel_left (-u) hn_ne, hq_def] at this
        linarith
      have hnonneg : 0 ≤ u + ((s / n : ℕ) : ℤ) := by linarith
      have hto : ((Int.toNat (u + ((s / n : ℕ) : ℤ)) : ℕ) : ℤ) = u + ((s / n : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hnonneg
      have hkle : Int.toNat (u + ((s / n : ℕ) : ℤ)) ≤ 2 * (s / n) := by
        have : ((Int.toNat (u + ((s / n : ℕ) : ℤ)) : ℕ) : ℤ) ≤ ((2 * (s / n) : ℕ) : ℤ) := by
          rw [hto, Nat.cast_mul, Nat.cast_ofNat]; linarith
        exact_mod_cast this
      refine ⟨Int.toNat (u + ((s / n : ℕ) : ℤ)), Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), ?_⟩
      have hge : n * Int.toNat (u + ((s / n : ℕ) : ℤ)) ≤ s + n * (s / n) := hmul_le _ hkle
      have hz : ((s + n * (s / n) - n * Int.toNat (u + ((s / n : ℕ) : ℤ)) : ℕ) : ℤ) = (t : ℤ) := by
        rw [Int.ofNat_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hto]
        linarith
      exact_mod_cast hz
  rw [hbij, Finset.card_range, Nat.add_comm]

private lemma cyclicInvDim_even_closed (n r : ℕ) (hn : 1 ≤ n) :
    cyclicInvDim (2 * n) r = if r % 2 = 1 then 0 else 1 + 2 * ((r / 2) / n) := by
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · have hmod : (2 * s) % 2 ≠ 1 := by simp [Nat.mul_mod_right]
    have hdiv : (2 * s) / 2 = s := Nat.mul_div_right s (by decide)
    rw [if_neg hmod, hdiv]
    exact cyclicInvDim_even_closed_aux n s hn
  · have hmod : (2 * s + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod_right]
    rw [if_pos hmod]
    exact cyclicInvDim_odd_zero n s

private noncomputable def bdHalfSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => if 2 ∣ k then (((k / 2) / n : ℕ) : ℤ) else 0)

private lemma binaryDihedralInvDim_decomp (n k : ℕ) :
    (binaryDihedralInvDim n k : ℤ) =
      (if 4 ∣ k then (1 : ℤ) else 0) + (if 2 ∣ k then (((k / 2) / n : ℕ) : ℤ) else 0) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · unfold binaryDihedralInvDim
    have h2 : 2 ∣ 2 * s := dvd_mul_right 2 s
    have hdiv : (2 * s) / 2 = s := Nat.mul_div_right s (by decide)
    have hmod : (2 * s) % 2 ≠ 1 := by simp [Nat.mul_mod_right]
    rw [if_neg hmod, hdiv, if_pos h2]
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · have h4 : 4 ∣ 2 * (2 * t) := ⟨t, by ring⟩
      have hm : (2 * t) % 2 = 0 := Nat.mul_mod_right 2 t
      rw [if_pos hm, if_pos h4, Nat.cast_add, Nat.cast_one]
    · have h4 : ¬ 4 ∣ 2 * (2 * t + 1) := by
        rintro ⟨q, hq⟩; omega
      have hm : ¬ (2 * t + 1) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod_right]
      rw [if_neg hm, if_neg h4, zero_add]
  · unfold binaryDihedralInvDim
    have hmod : (2 * s + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod_right]
    have h2 : ¬ 2 ∣ (2 * s + 1) := by rintro ⟨q, hq⟩; omega
    have h4 : ¬ 4 ∣ (2 * s + 1) := by rintro ⟨q, hq⟩; omega
    rw [if_pos hmod, if_neg h4, if_neg h2]; rfl

private lemma one_sub_X_pow_mul_bdHalfSeries (n : ℕ) (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ (2 * n)) * bdHalfSeries n =
      PowerSeries.X ^ (2 * n) * geomSeries (R := ℤ) 2 := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, coeff_X_pow_mul]
  simp only [bdHalfSeries, geomSeries, PowerSeries.coeff_mk]
  by_cases hle : 2 * n ≤ k
  · rw [if_pos hle, if_pos hle]
    rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
    · have hns : n ≤ s := Nat.le_of_mul_le_mul_left hle (by decide : 0 < 2)
      have hsub : 2 * s - 2 * n = 2 * (s - n) := (Nat.mul_sub_left_distrib 2 s n).symm
      have h2a : 2 ∣ 2 * s := dvd_mul_right 2 s
      have h2b : 2 ∣ 2 * (s - n) := dvd_mul_right 2 (s - n)
      rw [hsub, if_pos h2a, if_pos h2b, Nat.mul_div_right s (by decide), Nat.mul_div_right (s - n) (by decide)]
      have hstep : s / n = (s - n) / n + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hns]
        exact Nat.add_div_right (s - n) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      rw [hstep, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, if_pos h2b]
    · have h2a : ¬ 2 ∣ (2 * s + 1) := by rintro ⟨q, hq⟩; omega
      have h2b : ¬ 2 ∣ (2 * s + 1 - 2 * n) := by rintro ⟨q, hq⟩; omega
      rw [if_neg h2a, if_neg h2b, if_neg h2b, sub_zero]
  · rw [if_neg hle, if_neg hle, sub_zero]
    by_cases h2 : 2 ∣ k
    · rw [if_pos h2]
      have hlt : k / 2 < n := Nat.div_lt_of_lt_mul (Nat.lt_of_not_ge hle)
      rw [Nat.div_eq_of_lt hlt]; rfl
    · rw [if_neg h2]

private lemma binaryDihedralInvDim_eq_kleinCoeff (n r : ℕ) (hn : 2 ≤ n) :
    binaryDihedralInvDim n r = kleinCoeff 4 (2 * n) (2 * n + 2) r := by
  have hdecomp : PowerSeries.mk (fun k => (binaryDihedralInvDim n k : ℤ)) =
      geomSeries (R := ℤ) 4 + bdHalfSeries n := by
    ext k
    simp only [map_add, geomSeries, bdHalfSeries, PowerSeries.coeff_mk]
    exact binaryDihedralInvDim_decomp n k
  have hF : ((1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ (2 * n))) *
      PowerSeries.mk (fun k => (binaryDihedralInvDim n k : ℤ)) =
      1 + PowerSeries.X ^ (2 * n + 2) := by
    rw [hdecomp, mul_add]
    have ht1 : (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ (2 * n)) * geomSeries (R := ℤ) 4 =
        1 - PowerSeries.X ^ (2 * n) := by
      rw [mul_comm (1 - PowerSeries.X ^ 4), mul_assoc, one_sub_X_pow_mul_geomSeries 4 (by decide), mul_one]
    have h4fac : (1 - PowerSeries.X ^ 4 : PowerSeries ℤ) =
        (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) := by
      rw [add_mul, one_mul, mul_sub, mul_one, ← pow_add]; abel
    have ht2 : (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ (2 * n)) * bdHalfSeries n =
        PowerSeries.X ^ (2 * n) + PowerSeries.X ^ (2 * n + 2) := by
      rw [mul_assoc, one_sub_X_pow_mul_bdHalfSeries n (Nat.le_trans (by decide) hn),
        h4fac, mul_assoc (1 + PowerSeries.X ^ 2),
        mul_left_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ (2 * n)),
        one_sub_X_pow_mul_geomSeries 2 (by decide), mul_one,
        add_mul, one_mul, mul_comm (PowerSeries.X ^ 2), ← pow_add]
    rw [ht1, ht2]
    abel
  have hK : ((1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ (2 * n))) *
      kleinSeries (R := ℤ) 4 (2 * n) (2 * n + 2) =
      1 + PowerSeries.X ^ (2 * n + 2) :=
    kleinSeries_mul_denom 4 (2 * n) (2 * n + 2) (by decide) (by omega)
  have hD1 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ (2 * n)) : PowerSeries ℤ) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (show 1 ≤ 4 by decide),
      constantCoeff_one_sub_X_pow (show 1 ≤ 2 * n by omega), mul_one]
  have heq := powerSeries_cancel_const_one hD1 (hF.trans hK.symm)
  have hcoeff := congrArg (PowerSeries.coeff r) heq
  simp only [kleinSeries, PowerSeries.coeff_mk] at hcoeff
  exact_mod_cast hcoeff

theorem binaryDihedral_charAvg_eq_invDim_and_klein (n r : ℕ) (hn : 2 ≤ n) :
    binaryDihedralCharAvg n r = (binaryDihedralInvDim n r : ℂ) ∧
      binaryDihedralInvDim n r = kleinCoeff 4 (2 * n) (2 * n + 2) r := by
  refine ⟨?_, binaryDihedralInvDim_eq_kleinCoeff n r hn⟩
  have hcyc := cyclic_charAvg_eq_invDim (2 * n) r (by omega)
  unfold binaryDihedralCharAvg
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : (2 * n : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hsum : ∑ j ∈ Finset.range (2 * n),
      chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (2 * n : ℂ))) r =
      (2 * n : ℂ) * (cyclicInvDim (2 * n) r : ℂ) := by
    unfold cyclicCharAvg at hcyc
    have hcast : ((2 * n : ℕ) : ℂ) = (2 * n : ℂ) := by push_cast; ring
    rw [hcast] at hcyc
    calc ∑ j ∈ Finset.range (2 * n), chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (2 * n : ℂ))) r
        = (2 * n : ℂ) * ((2 * n : ℂ)⁻¹ *
            ∑ j ∈ Finset.range (2 * n), chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (2 * n : ℂ))) r) := by
          field_simp [h2n0]
      _ = (2 * n : ℂ) * (cyclicInvDim (2 * n) r : ℂ) := by rw [hcyc]
  rw [hsum, cyclicInvDim_even_closed n r (by omega), chebU_zero_closed (R := ℂ) r]
  unfold binaryDihedralInvDim
  by_cases ho : r % 2 = 1
  · simp [ho]
  · simp only [ho, ↓reduceIte]
    by_cases he : (r / 2) % 2 = 0
    · simp only [he, ↓reduceIte]; push_cast; field_simp [hn0]; ring
    · simp only [he, ↓reduceIte]; push_cast; field_simp [hn0]; ring

/-! ### Reflective Univariate `ℤ[y]` Normalizer (Pure Kernel `rfl`, Tiny Proof Trees for `SafeVerify`) -/

private def polyCons (a : ℤ) (l : List ℤ) : List ℤ :=
  match l with
  | [] => if a == 0 then [] else [a]
  | _ => a :: l

private def evalPoly {A : Type*} [CommRing A] (y : A) : List ℤ → A
  | [] => 0
  | a :: l => (a : A) + y * evalPoly y l

private lemma evalPoly_polyCons {A : Type*} [CommRing A] (y : A) (a : ℤ) (l : List ℤ) :
    evalPoly y (polyCons a l) = (a : A) + y * evalPoly y l := by
  cases l with
  | nil =>
    unfold polyCons
    by_cases h : a = 0
    · subst h; simp [evalPoly]
    · have hb : (a == 0) = false := beq_false_of_ne h
      simp [hb, evalPoly]
  | cons b t => rfl

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => polyCons (a + b) (polyAdd p q)

private lemma evalPoly_polyAdd {A : Type*} [CommRing A] (y : A) :
    ∀ p q : List ℤ, evalPoly y (polyAdd p q) = evalPoly y p + evalPoly y q
  | [], q => by simp [polyAdd, evalPoly]
  | a :: p, [] => by simp [polyAdd, evalPoly]
  | a :: p, b :: q => by
    simp only [polyAdd, evalPoly_polyCons, evalPoly, Int.cast_add, evalPoly_polyAdd y p q, mul_add]
    abel

private def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => polyCons (c * a) (polyScale c p)

private lemma evalPoly_polyScale {A : Type*} [CommRing A] (y : A) (c : ℤ) :
    ∀ p : List ℤ, evalPoly y (polyScale c p) = (c : A) * evalPoly y p
  | [] => by simp [polyScale, evalPoly]
  | a :: p => by
    simp only [polyScale, evalPoly_polyCons, evalPoly, Int.cast_mul, evalPoly_polyScale y c p, mul_add, mul_left_comm]

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (polyCons 0 (polyMul p q))

private lemma evalPoly_polyMul {A : Type*} [CommRing A] (y : A) :
    ∀ p q : List ℤ, evalPoly y (polyMul p q) = evalPoly y p * evalPoly y q
  | [], q => by simp [polyMul, evalPoly]
  | a :: p, q => by
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_polyCons, evalPoly,
      Int.cast_zero, zero_add, evalPoly_polyMul y p q, add_mul, mul_assoc]

private def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyScale (-1) q)

private lemma evalPoly_polySub {A : Type*} [CommRing A] (y : A) (p q : List ℤ) :
    evalPoly y (polySub p q) = evalPoly y p - evalPoly y q := by
  simp only [polySub, evalPoly_polyAdd, evalPoly_polyScale, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]

private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private lemma evalPoly_polyPow {A : Type*} [CommRing A] (y : A) (p : List ℤ) :
    ∀ k : ℕ, evalPoly y (polyPow p k) = (evalPoly y p) ^ k
  | 0 => by simp [polyPow, evalPoly]
  | k + 1 => by
    simp only [polyPow, evalPoly_polyMul, evalPoly_polyPow y p k, pow_succ']

private inductive PE where
  | one
  | ofNat (n : ℕ)
  | x
  | add (p q : PE)
  | sub (p q : PE)
  | mul (p q : PE)
  | pow (p : PE) (k : ℕ)

private def PE.eval {A : Type*} [CommRing A] (y : A) : PE → A
  | .one => 1
  | .ofNat n => (n : A)
  | .x => y
  | .add p q => p.eval y + q.eval y
  | .sub p q => p.eval y - q.eval y
  | .mul p q => p.eval y * q.eval y
  | .pow p k => (p.eval y) ^ k

private def PE.norm : PE → List ℤ
  | .one => [1]
  | .ofNat n => polyCons (n : ℤ) []
  | .x => [0, 1]
  | .add p q => polyAdd p.norm q.norm
  | .sub p q => polySub p.norm q.norm
  | .mul p q => polyMul p.norm q.norm
  | .pow p k => polyPow p.norm k

private lemma PE.eval_norm {A : Type*} [CommRing A] (y : A) :
    ∀ p : PE, evalPoly y p.norm = p.eval y
  | .one => by simp [PE.norm, PE.eval, evalPoly]
  | .ofNat n => by simp [PE.norm, PE.eval, evalPoly_polyCons, evalPoly]
  | .x => by simp [PE.norm, PE.eval, evalPoly]
  | .add p q => by simp [PE.norm, PE.eval, evalPoly_polyAdd, PE.eval_norm y p, PE.eval_norm y q]
  | .sub p q => by simp [PE.norm, PE.eval, evalPoly_polySub, PE.eval_norm y p, PE.eval_norm y q]
  | .mul p q => by simp [PE.norm, PE.eval, evalPoly_polyMul, PE.eval_norm y p, PE.eval_norm y q]
  | .pow p k => by simp [PE.norm, PE.eval, evalPoly_polyPow, PE.eval_norm y p]

private lemma PE.eq_of_norm {A : Type*} [CommRing A] (y : A) (p q : PE)
    (h : p.norm = q.norm) : p.eval y = q.eval y := by
  rw [← PE.eval_norm y p, ← PE.eval_norm y q, h]

private abbrev p1 : PE := .one
private abbrev px : PE := .x
private abbrev pn (n : ℕ) : PE := .ofNat n
private abbrev pa : PE → PE → PE := .add
private abbrev ps : PE → PE → PE := .sub
private abbrev pm : PE → PE → PE := .mul
private abbrev pp : PE → ℕ → PE := .pow

private lemma poly_2T_id {A : Type*} [CommRing A] (y : A) :
    ((1 + y + y ^ 2) * (1 + y) * (1 + y ^ 2)) * (2 * (1 + y))
    + 6 * ((1 - y ^ 3) * (1 - y) * (1 + y ^ 2))
    + 8 * ((1 - y) * (1 - y ^ 4)) * (2 * (1 + y)) = 24 * (1 + y ^ 6) := by
  have h := PE.eq_of_norm y
    (pa (pa
      (pm (pm (pm (pa (pa p1 px) (pp px 2)) (pa p1 px)) (pa p1 (pp px 2))) (pm (pn 2) (pa p1 px)))
      (pm (pn 6) (pm (pm (ps p1 (pp px 3)) (ps p1 px)) (pa p1 (pp px 2)))))
      (pm (pm (pn 8) (pm (ps p1 px) (ps p1 (pp px 4)))) (pm (pn 2) (pa p1 px))))
    (pm (pn 24) (pa p1 (pp px 6))) rfl
  simpa only [PE.eval, Nat.cast_ofNat] using h

private lemma poly_2O_id {A : Type*} [CommRing A] (y : A) :
    ((1 + y) * (1 + y ^ 2) * (1 + y + y ^ 2) * (1 + y ^ 3)) * (2 * (1 + y))
    + 18 * ((1 - y) * (1 + y ^ 2) * (1 - y ^ 6))
    + 8 * ((1 - y ^ 4) * (1 - y) * (1 + y ^ 3)) * (2 * (1 + y))
    + 6 * ((1 - y ^ 2) * (1 - y ^ 6)) * (2 * (1 + y)) = 48 * (1 + y ^ 9) := by
  have h := PE.eq_of_norm y
    (pa (pa (pa
      (pm (pm (pm (pm (pa p1 px) (pa p1 (pp px 2))) (pa (pa p1 px) (pp px 2))) (pa p1 (pp px 3))) (pm (pn 2) (pa p1 px)))
      (pm (pn 18) (pm (pm (ps p1 px) (pa p1 (pp px 2))) (ps p1 (pp px 6)))))
      (pm (pm (pn 8) (pm (pm (ps p1 (pp px 4)) (ps p1 px)) (pa p1 (pp px 3)))) (pm (pn 2) (pa p1 px))))
      (pm (pm (pn 6) (pm (ps p1 (pp px 2)) (ps p1 (pp px 6)))) (pm (pn 2) (pa p1 px))))
    (pm (pn 48) (pa p1 (pp px 9))) rfl
  simpa only [PE.eval, Nat.cast_ofNat] using h

private lemma poly_2I_id {A : Type*} [CommRing A] (y : A) :
    ((1 + y + y ^ 2) * (1 + y ^ 3) * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) * (1 + y ^ 5)) * (2 * (1 + y))
    + 30 * ((1 - y) * (1 + y ^ 2 + y ^ 4) * (1 - y ^ 10))
    + 20 * ((1 - y) * (1 + y ^ 3) * (1 - y ^ 10)) * (2 * (1 + y))
    + 12 * ((1 - y ^ 6) * (1 - y) * (1 + y ^ 5)) * (2 * (1 + y) * (2 + y + 2 * y ^ 2)) = 120 * (1 + y ^ 15) := by
  have h := PE.eq_of_norm y
    (pa (pa (pa
      (pm (pm (pm (pm (pa (pa p1 px) (pp px 2)) (pa p1 (pp px 3)))
        (pa (pa (pa (pa p1 px) (pp px 2)) (pp px 3)) (pp px 4))) (pa p1 (pp px 5))) (pm (pn 2) (pa p1 px)))
      (pm (pn 30) (pm (pm (ps p1 px) (pa (pa p1 (pp px 2)) (pp px 4))) (ps p1 (pp px 10)))))
      (pm (pm (pn 20) (pm (pm (ps p1 px) (pa p1 (pp px 3))) (ps p1 (pp px 10)))) (pm (pn 2) (pa p1 px))))
      (pm (pm (pn 12) (pm (pm (ps p1 (pp px 6)) (ps p1 px)) (pa p1 (pp px 5))))
        (pm (pm (pn 2) (pa p1 px)) (pa (pa (pn 2) px) (pm (pn 2) (pp px 2))))))
    (pm (pn 120) (pa p1 (pp px 15))) rfl
  simpa only [PE.eval, Nat.cast_ofNat] using h

private lemma factor_D_2T {A : Type*} [CommRing A] (y : A) :
    ((1 - y ^ 3) * (1 - y ^ 4) = (1 - 2 * y + y ^ 2) * ((1 + y + y ^ 2) * (1 + y) * (1 + y ^ 2))) ∧
    ((1 - y ^ 3) * (1 - y ^ 4) = (1 + y) * ((1 - y ^ 3) * (1 - y) * (1 + y ^ 2))) ∧
    ((1 - y ^ 3) * (1 - y ^ 4) = (1 + y + y ^ 2) * ((1 - y) * (1 - y ^ 4))) := by
  let lhs := pm (ps p1 (pp px 3)) (ps p1 (pp px 4))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (ps p1 (pm (pn 2) px)) (pp px 2)) (pm (pm (pa (pa p1 px) (pp px 2)) (pa p1 px)) (pa p1 (pp px 2)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa p1 px) (pm (pm (ps p1 (pp px 3)) (ps p1 px)) (pa p1 (pp px 2)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (pa p1 px) (pp px 2)) (pm (ps p1 px) (ps p1 (pp px 4)))) rfl

private lemma factor_D_2O {A : Type*} [CommRing A] (y : A) :
    ((1 - y ^ 4) * (1 - y ^ 6) = (1 - 2 * y + y ^ 2) * ((1 + y) * (1 + y ^ 2) * (1 + y + y ^ 2) * (1 + y ^ 3))) ∧
    ((1 - y ^ 4) * (1 - y ^ 6) = (1 + y) * ((1 - y) * (1 + y ^ 2) * (1 - y ^ 6))) ∧
    ((1 - y ^ 4) * (1 - y ^ 6) = (1 + y + y ^ 2) * ((1 - y ^ 4) * (1 - y) * (1 + y ^ 3))) ∧
    ((1 - y ^ 4) * (1 - y ^ 6) = (1 + y ^ 2) * ((1 - y ^ 2) * (1 - y ^ 6))) := by
  let lhs := pm (ps p1 (pp px 4)) (ps p1 (pp px 6))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (ps p1 (pm (pn 2) px)) (pp px 2))
        (pm (pm (pm (pa p1 px) (pa p1 (pp px 2))) (pa (pa p1 px) (pp px 2))) (pa p1 (pp px 3)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa p1 px) (pm (pm (ps p1 px) (pa p1 (pp px 2))) (ps p1 (pp px 6)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (pa p1 px) (pp px 2)) (pm (pm (ps p1 (pp px 4)) (ps p1 px)) (pa p1 (pp px 3)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa p1 (pp px 2)) (pm (ps p1 (pp px 2)) (ps p1 (pp px 6)))) rfl

private lemma factor_D_2I {A : Type*} [CommRing A] (y : A) :
    ((1 - y ^ 6) * (1 - y ^ 10) = (1 - 2 * y + y ^ 2) * ((1 + y + y ^ 2) * (1 + y ^ 3) * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) * (1 + y ^ 5))) ∧
    ((1 - y ^ 6) * (1 - y ^ 10) = (1 + y) * ((1 - y) * (1 + y ^ 2 + y ^ 4) * (1 - y ^ 10))) ∧
    ((1 - y ^ 6) * (1 - y ^ 10) = (1 + y + y ^ 2) * ((1 - y) * (1 + y ^ 3) * (1 - y ^ 10))) ∧
    ((1 - y ^ 6) * (1 - y ^ 10) = (1 + y + y ^ 2 + y ^ 3 + y ^ 4) * ((1 - y ^ 6) * (1 - y) * (1 + y ^ 5))) := by
  let lhs := pm (ps p1 (pp px 6)) (ps p1 (pp px 10))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (ps p1 (pm (pn 2) px)) (pp px 2))
        (pm (pm (pm (pa (pa p1 px) (pp px 2)) (pa p1 (pp px 3)))
          (pa (pa (pa (pa p1 px) (pp px 2)) (pp px 3)) (pp px 4))) (pa p1 (pp px 5)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa p1 px) (pm (pm (ps p1 px) (pa (pa p1 (pp px 2)) (pp px 4))) (ps p1 (pp px 10)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (pa p1 px) (pp px 2)) (pm (pm (ps p1 px) (pa p1 (pp px 3))) (ps p1 (pp px 10)))) rfl
  · simpa only [lhs, PE.eval, Nat.cast_ofNat] using PE.eq_of_norm y lhs
      (pm (pa (pa (pa (pa p1 px) (pp px 2)) (pp px 3)) (pp px 4))
        (pm (pm (ps p1 (pp px 6)) (ps p1 px)) (pa p1 (pp px 5)))) rfl

private lemma conj_quad_alg {A : Type*} [CommRing A] (b x : A) :
    (1 - b * x + x ^ 2) * (1 - -b * x + x ^ 2) = 1 + (2 - b * b) * x ^ 2 + x ^ 4 := by
  have h1 : 1 - b * x + x ^ 2 = (1 + x ^ 2) - b * x := by abel
  have h2 : 1 - -b * x + x ^ 2 = (1 + x ^ 2) + b * x := by rw [neg_mul, sub_neg_eq_add]; abel
  rw [h1, h2, mul_comm, ← sq_sub_sq, add_sq, one_pow, mul_one, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl,
    sub_mul, sq b]
  abel

private lemma pair_conj_denom_mul (c : ℝ) :
    molienDenom c * molienDenom (-c) =
      1 + PowerSeries.C (2 - 4 * c ^ 2) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  rw [molienDenom, molienDenom]
  have h1 : PowerSeries.C (2 * -c) = - PowerSeries.C (2 * c) := by rw [mul_neg, map_neg]
  have h2 : PowerSeries.C (2 - 4 * c ^ 2) = 2 - PowerSeries.C (2 * c) * PowerSeries.C (2 * c) := by
    rw [← map_mul, ← map_ofNat PowerSeries.C 2, ← map_sub]; congr 1; ring
  rw [h1, h2]
  exact conj_quad_alg (PowerSeries.C (2 * c)) PowerSeries.X

private lemma prod_mul_add {A : Type*} [CommRing A] (q1 q2 s1 s2 : A) :
    q1 * q2 * (s1 + s2) = q2 * (q1 * s1) + q1 * (q2 * s2) := by
  rw [mul_add, mul_assoc q1 q2 s2, mul_comm q1 q2, mul_assoc q2 q1 s1]

private lemma pair_conj_cheb_sum (c : ℝ) :
    (1 + PowerSeries.C (2 - 4 * c ^ 2) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      (chebUSeries c + chebUSeries (-c)) = 2 * (1 + PowerSeries.X ^ 2) := by
  rw [← pair_conj_denom_mul c, prod_mul_add,
    molienDenom_mul_chebUSeries c, mul_one,
    molienDenom_mul_chebUSeries (-c), mul_one,
    molienDenom, molienDenom]
  have hneg : PowerSeries.C (2 * -c) = - PowerSeries.C (2 * c) := by rw [mul_neg, map_neg]
  rw [hneg, neg_mul, sub_neg_eq_add, two_mul (1 + PowerSeries.X ^ 2)]; abel

private lemma cheb_pair_one :
    (1 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) = 2 * (1 + PowerSeries.X ^ 2) := by
  have h := pair_conj_cheb_sum (1 : ℝ)
  have hc : (2 - 4 * (1 : ℝ) ^ 2 : ℝ) = -2 := by norm_num
  rw [hc, map_neg, map_ofNat, neg_mul, ← sub_eq_add_neg] at h
  exact h

private lemma cheb_zero_mul :
    (1 + PowerSeries.X ^ 2) * chebUSeries (0 : ℝ) = 1 := by
  have h := molienDenom_mul_chebUSeries (0 : ℝ)
  simp only [molienDenom, mul_zero, map_zero, zero_mul, sub_zero] at h
  exact h

private lemma cheb_pair_half :
    (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ))) = 2 * (1 + PowerSeries.X ^ 2) := by
  have h := pair_conj_cheb_sum (1 / 2 : ℝ)
  have hc : (2 - 4 * (1 / 2 : ℝ) ^ 2 : ℝ) = 1 := by norm_num
  rw [hc, map_one, one_mul] at h; exact h

private lemma cheb_pair_sqrt2 :
    (1 + PowerSeries.X ^ 4) *
      (chebUSeries (Real.sqrt 2 / 2) + chebUSeries (-(Real.sqrt 2 / 2))) = 2 * (1 + PowerSeries.X ^ 2) := by
  have h := pair_conj_cheb_sum (Real.sqrt 2 / 2)
  have hc : (2 - 4 * (Real.sqrt 2 / 2) ^ 2 : ℝ) = 0 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hc] at h; simpa using h

private lemma cos_two_pi_div_3_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_three_pi_div_4_val : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma cos_two_pi_div_5_val : Real.cos (2 * Real.pi / 5) = (-1 + Real.sqrt 5) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : ((1 + Real.sqrt 5) / 4) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
  rw [h1, hsq5]; ring

private lemma cos_three_pi_div_5_val : Real.cos (3 * Real.pi / 5) = -((-1 + Real.sqrt 5) / 4) := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub, cos_two_pi_div_5_val]

private lemma cos_four_pi_div_5_val : Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]

private lemma pow_X_sq (n : ℕ) {R : Type*} [CommRing R] :
    (PowerSeries.X ^ 2 : PowerSeries R) ^ n = PowerSeries.X ^ (2 * n) := by
  rw [← pow_mul]

private lemma gold_quad_mul {A : Type*} [CommRing A] (a b y : A) (hadd : a + b = 1) (hmul : a * b = -1) :
    (1 + a * y + y ^ 2) * (1 + b * y + y ^ 2) = 1 + y + y ^ 2 + y ^ 3 + y ^ 4 := by
  have h1 : (1 + a * y + y ^ 2) * (1 + b * y + y ^ 2) =
      1 + (a + b) * y + (2 + a * b) * y ^ 2 + (a + b) * y ^ 3 + y ^ 4 := by
    have ha : (1 + y ^ 2) * (1 + y ^ 2) = 1 + 2 * y ^ 2 + y ^ 4 := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ← pow_add, show (2 : ℕ) + 2 = 4 by rfl, two_mul]; abel
    have hb : (1 + a * y + y ^ 2) = (1 + y ^ 2) + a * y := by abel
    have hc : (1 + b * y + y ^ 2) = (1 + y ^ 2) + b * y := by abel
    rw [hb, hc, add_mul, mul_add (1 + y ^ 2), mul_add (a * y), ha]
    have hd : (1 + y ^ 2) * (b * y) + a * y * (1 + y ^ 2) = (a + b) * y + (a + b) * y ^ 3 := by
      rw [add_mul, mul_add, one_mul, mul_one, add_mul, add_mul]
      have h3a : y ^ 2 * (b * y) = b * y ^ 3 := by rw [mul_left_comm, ← pow_succ]
      have h3b : a * y * y ^ 2 = a * y ^ 3 := by rw [mul_assoc, ← pow_succ']
      rw [h3a, h3b]; abel
    have he : a * y * (b * y) = (a * b) * y ^ 2 := by
      rw [sq, mul_assoc a y, mul_left_comm y b y, ← mul_assoc a b]
    rw [add_mul 2 (a * b) (y ^ 2), he]
    calc 1 + 2 * y ^ 2 + y ^ 4 + (1 + y ^ 2) * (b * y) + (a * y * (1 + y ^ 2) + a * b * y ^ 2)
        = (1 + 2 * y ^ 2 + y ^ 4) + ((1 + y ^ 2) * (b * y) + a * y * (1 + y ^ 2)) + a * b * y ^ 2 := by abel
      _ = (1 + 2 * y ^ 2 + y ^ 4) + ((a + b) * y + (a + b) * y ^ 3) + a * b * y ^ 2 := by rw [hd]
      _ = 1 + (a + b) * y + (2 * y ^ 2 + a * b * y ^ 2) + (a + b) * y ^ 3 + y ^ 4 := by abel
  rw [h1, hadd, hmul, one_mul, one_mul]
  have h21 : (2 : A) + -1 = 1 := by norm_num
  rw [h21, one_mul]

private lemma gold_quad_add {A : Type*} [CommRing A] (a b y : A) (hadd : a + b = 1) :
    (1 + a * y + y ^ 2) + (1 + b * y + y ^ 2) = 2 + y + 2 * y ^ 2 := by
  calc (1 + a * y + y ^ 2) + (1 + b * y + y ^ 2)
      = (1 + 1) + (a + b) * y + (y ^ 2 + y ^ 2) := by rw [add_mul]; abel
    _ = 2 + y + 2 * y ^ 2 := by rw [hadd, one_mul, ← two_mul (y ^ 2), show (1 : A) + 1 = 2 by norm_num]

private lemma cheb_gold_sum :
    (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 + PowerSeries.X ^ 6 + PowerSeries.X ^ 8) *
      ((chebUSeries ((1 + Real.sqrt 5) / 4) + chebUSeries (-((1 + Real.sqrt 5) / 4))) +
       (chebUSeries ((-1 + Real.sqrt 5) / 4) + chebUSeries (-((-1 + Real.sqrt 5) / 4)))) =
      2 * (1 + PowerSeries.X ^ 2) * (2 + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 4) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hv1 : 2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2 = (1 - Real.sqrt 5) / 2 := by
    have : ((1 + Real.sqrt 5) / 4) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
    rw [this, hsq5]; ring
  have hv2 : 2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2 = (1 + Real.sqrt 5) / 2 := by
    have : ((-1 + Real.sqrt 5) / 4) ^ 2 = (1 - 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
    rw [this, hsq5]; ring
  have hsum : (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2) + (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2) = 1 := by
    rw [hv1, hv2]; ring
  have hprod : (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2) * (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2) = -1 := by
    rw [hv1, hv2]
    have : (1 - Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) = (1 - Real.sqrt 5 ^ 2) / 4 := by ring
    rw [this, hsq5]; norm_num
  have haddC : PowerSeries.C (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2) +
      PowerSeries.C (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2) = 1 := by
    rw [← map_add, hsum, map_one]
  have hmulC : PowerSeries.C (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2) *
      PowerSeries.C (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2) = -1 := by
    rw [← map_mul, hprod, map_neg, map_one]
  have hQ12 := gold_quad_mul
    (PowerSeries.C (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2))
    (PowerSeries.C (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2))
    (PowerSeries.X ^ 2) haddC hmulC
  simp only [pow_X_sq] at hQ12
  have hqsum := gold_quad_add
    (PowerSeries.C (2 - 4 * ((1 + Real.sqrt 5) / 4) ^ 2))
    (PowerSeries.C (2 - 4 * ((-1 + Real.sqrt 5) / 4) ^ 2))
    (PowerSeries.X ^ 2) haddC
  simp only [pow_X_sq] at hqsum
  rw [← hQ12, prod_mul_add,
    pair_conj_cheb_sum ((1 + Real.sqrt 5) / 4), pair_conj_cheb_sum ((-1 + Real.sqrt 5) / 4),
    ← add_mul, add_comm, mul_comm _ (2 * (1 + PowerSeries.X ^ 2)), hqsum]

private lemma scale_cancel_real (k : ℝ) (hk : k ≠ 0) {A B : PowerSeries ℝ}
    (h : PowerSeries.C k * A = PowerSeries.C k * B) : A = B := by
  have hmul := congrArg (fun x => PowerSeries.C k⁻¹ * x) h
  have hinv : PowerSeries.C k⁻¹ * PowerSeries.C k = 1 := by rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  simpa only [← mul_assoc, hinv, one_mul] using hmul

theorem binaryTetrahedral_charAvg_eq_klein (r : ℕ) :
    binaryTetrahedralCharAvg r = (kleinCoeff 6 8 12 r : ℝ) := by
  have hS : PowerSeries.mk binaryTetrahedralCharAvg = PowerSeries.C (1 / 24 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      6 * chebUSeries (0 : ℝ) +
      8 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ)))) := by
    ext k
    simp only [binaryTetrahedralCharAvg, chebUSeries,
      Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three, cos_two_pi_div_3_val,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (6 : PowerSeries ℝ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm,
      show (8 : PowerSeries ℝ) = PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm]
    simp only [one_mul, mul_add, add_assoc]
  have h24 : ((1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 8)) *
      (PowerSeries.C (24 : ℝ) * PowerSeries.mk binaryTetrahedralCharAvg) =
      PowerSeries.C (24 : ℝ) * (1 + PowerSeries.X ^ 12) := by
    have hC : PowerSeries.C (24 : ℝ) * PowerSeries.C (1 / 24 : ℝ) = 1 := by rw [← map_mul]; norm_num
    rw [hS, ← mul_assoc (PowerSeries.C 24), hC, one_mul, mul_add, mul_add]
    have ⟨hf1, hf2, hf3⟩ := factor_D_2T (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hf1 hf2 hf3
    conv_lhs => arg 1; arg 1; rw [hf1, mul_comm (1 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_one]
    conv_lhs => arg 1; arg 2; rw [hf2, ← mul_assoc, mul_comm _ (6 : PowerSeries ℝ), mul_assoc (6 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2), mul_assoc, cheb_zero_mul, mul_one]
    conv_lhs => arg 2; rw [hf3, ← mul_assoc, mul_comm _ (8 : PowerSeries ℝ), mul_assoc (8 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_half, ← mul_assoc]
    have hp := poly_2T_id (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hp
    rw [show PowerSeries.C (24 : ℝ) = 24 from map_ofNat PowerSeries.C 24]
    exact hp
  have hK : ((1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 8)) *
      (PowerSeries.C (24 : ℝ) * kleinSeries (R := ℝ) 6 8 12) =
      PowerSeries.C (24 : ℝ) * (1 + PowerSeries.X ^ 12) := by
    rw [mul_left_comm, kleinSeries_mul_denom 6 8 12 (by decide) (by decide)]
  have hD1 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 8) : PowerSeries ℝ) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (show 1 ≤ 6 by decide),
      constantCoeff_one_sub_X_pow (show 1 ≤ 8 by decide), mul_one]
  have hSeq := scale_cancel_real 24 (by norm_num) (powerSeries_cancel_const_one hD1 (h24.trans hK.symm))
  simpa [kleinSeries] using congrArg (PowerSeries.coeff r) hSeq

theorem binaryOctahedral_charAvg_eq_klein (r : ℕ) :
    binaryOctahedralCharAvg r = (kleinCoeff 8 12 18 r : ℝ) := by
  have hS : PowerSeries.mk binaryOctahedralCharAvg = PowerSeries.C (1 / 48 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      18 * chebUSeries (0 : ℝ) +
      8 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ))) +
      6 * (chebUSeries (Real.sqrt 2 / 2) + chebUSeries (-(Real.sqrt 2 / 2)))) := by
    ext k
    simp only [binaryOctahedralCharAvg, chebUSeries,
      Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three, cos_two_pi_div_3_val,
      Real.cos_pi_div_four, cos_three_pi_div_4_val,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (18 : PowerSeries ℝ) = PowerSeries.C 18 from (map_ofNat PowerSeries.C 18).symm,
      show (8 : PowerSeries ℝ) = PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm,
      show (6 : PowerSeries ℝ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm]
    simp only [one_mul, mul_add, add_assoc]
  have h48 : ((1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 12)) *
      (PowerSeries.C (48 : ℝ) * PowerSeries.mk binaryOctahedralCharAvg) =
      PowerSeries.C (48 : ℝ) * (1 + PowerSeries.X ^ 18) := by
    have hC : PowerSeries.C (48 : ℝ) * PowerSeries.C (1 / 48 : ℝ) = 1 := by rw [← map_mul]; norm_num
    rw [hS, ← mul_assoc (PowerSeries.C 48), hC, one_mul, mul_add, mul_add, mul_add]
    have ⟨hf1, hf2, hf3, hf4⟩ := factor_D_2O (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hf1 hf2 hf3 hf4
    conv_lhs => arg 1; arg 1; arg 1; rw [hf1, mul_comm (1 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_one]
    conv_lhs => arg 1; arg 1; arg 2; rw [hf2, ← mul_assoc, mul_comm _ (18 : PowerSeries ℝ), mul_assoc (18 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2), mul_assoc, cheb_zero_mul, mul_one]
    conv_lhs => arg 1; arg 2; rw [hf3, ← mul_assoc, mul_comm _ (8 : PowerSeries ℝ), mul_assoc (8 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_half, ← mul_assoc]
    conv_lhs => arg 2; rw [hf4, ← mul_assoc, mul_comm _ (6 : PowerSeries ℝ), mul_assoc (6 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_sqrt2, ← mul_assoc]
    have hp := poly_2O_id (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hp
    rw [show PowerSeries.C (48 : ℝ) = 48 from map_ofNat PowerSeries.C 48]
    exact hp
  have hK : ((1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 12)) *
      (PowerSeries.C (48 : ℝ) * kleinSeries (R := ℝ) 8 12 18) =
      PowerSeries.C (48 : ℝ) * (1 + PowerSeries.X ^ 18) := by
    rw [mul_left_comm, kleinSeries_mul_denom 8 12 18 (by decide) (by decide)]
  have hD1 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 12) : PowerSeries ℝ) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (show 1 ≤ 8 by decide),
      constantCoeff_one_sub_X_pow (show 1 ≤ 12 by decide), mul_one]
  have hSeq := scale_cancel_real 48 (by norm_num) (powerSeries_cancel_const_one hD1 (h48.trans hK.symm))
  simpa [kleinSeries] using congrArg (PowerSeries.coeff r) hSeq

theorem binaryIcosahedral_charAvg_eq_klein (r : ℕ) :
    binaryIcosahedralCharAvg r = (kleinCoeff 12 20 30 r : ℝ) := by
  have hS : PowerSeries.mk binaryIcosahedralCharAvg = PowerSeries.C (1 / 120 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      30 * chebUSeries (0 : ℝ) +
      20 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ))) +
      12 * ((chebUSeries ((1 + Real.sqrt 5) / 4) + chebUSeries (-((1 + Real.sqrt 5) / 4))) +
            (chebUSeries ((-1 + Real.sqrt 5) / 4) + chebUSeries (-((-1 + Real.sqrt 5) / 4))))) := by
    ext k
    simp only [binaryIcosahedralCharAvg, chebUSeries,
      Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three, cos_two_pi_div_3_val,
      Real.cos_pi_div_five, cos_two_pi_div_5_val, cos_three_pi_div_5_val, cos_four_pi_div_5_val,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (30 : PowerSeries ℝ) = PowerSeries.C 30 from (map_ofNat PowerSeries.C 30).symm,
      show (20 : PowerSeries ℝ) = PowerSeries.C 20 from (map_ofNat PowerSeries.C 20).symm,
      show (12 : PowerSeries ℝ) = PowerSeries.C 12 from (map_ofNat PowerSeries.C 12).symm]
    congr 1
    simp only [one_mul, mul_add, add_assoc]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    rw [add_comm (12 * chebU (-((-1 + Real.sqrt 5) / 4)) k),
      add_left_comm (12 * chebU ((-1 + Real.sqrt 5) / 4) k)]
  have h120 : ((1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 20)) *
      (PowerSeries.C (120 : ℝ) * PowerSeries.mk binaryIcosahedralCharAvg) =
      PowerSeries.C (120 : ℝ) * (1 + PowerSeries.X ^ 30) := by
    have hC : PowerSeries.C (120 : ℝ) * PowerSeries.C (1 / 120 : ℝ) = 1 := by rw [← map_mul]; norm_num
    rw [hS, ← mul_assoc (PowerSeries.C 120), hC, one_mul, mul_add, mul_add, mul_add]
    have ⟨hf1, hf2, hf3, hf4⟩ := factor_D_2I (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hf1 hf2 hf3 hf4
    conv_lhs => arg 1; arg 1; arg 1; rw [hf1, mul_comm (1 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_one]
    conv_lhs => arg 1; arg 1; arg 2; rw [hf2, ← mul_assoc, mul_comm _ (30 : PowerSeries ℝ), mul_assoc (30 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2), mul_assoc, cheb_zero_mul, mul_one]
    conv_lhs => arg 1; arg 2; rw [hf3, ← mul_assoc, mul_comm _ (20 : PowerSeries ℝ), mul_assoc (20 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4), mul_assoc, cheb_pair_half, ← mul_assoc]
    conv_lhs => arg 2; rw [hf4, ← mul_assoc, mul_comm _ (12 : PowerSeries ℝ), mul_assoc (12 : PowerSeries ℝ),
      mul_comm (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 + PowerSeries.X ^ 6 + PowerSeries.X ^ 8), mul_assoc, cheb_gold_sum, ← mul_assoc]
    have hp := poly_2I_id (PowerSeries.X ^ 2 : PowerSeries ℝ)
    simp only [pow_X_sq] at hp
    rw [show PowerSeries.C (120 : ℝ) = 120 from map_ofNat PowerSeries.C 120]
    exact hp
  have hK : ((1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 20)) *
      (PowerSeries.C (120 : ℝ) * kleinSeries (R := ℝ) 12 20 30) =
      PowerSeries.C (120 : ℝ) * (1 + PowerSeries.X ^ 30) := by
    rw [mul_left_comm, kleinSeries_mul_denom 12 20 30 (by decide) (by decide)]
  have hD1 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 20) : PowerSeries ℝ) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (show 1 ≤ 12 by decide),
      constantCoeff_one_sub_X_pow (show 1 ≤ 20 by decide), mul_one]
  have hSeq := scale_cancel_real 120 (by norm_num) (powerSeries_cancel_const_one hD1 (h120.trans hK.symm))
  simpa [kleinSeries] using congrArg (PowerSeries.coeff r) hSeq

/-! ### Part III Proofs: Complete ADE Spectral Classification & Extremality of `S³ / 2I*` -/

private lemma cyclicInvDim_zero (m : ℕ) : cyclicInvDim m 0 = 1 := by
  unfold cyclicInvDim
  rw [show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.filter_singleton]
  simp

private lemma cyclicInvDim_two_pos (m : ℕ) : 0 < cyclicInvDim m 2 := by
  unfold cyclicInvDim
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp

theorem universal_ground_neg_triplet (G : ADESubgroup) :
    curlMultNeg G 0 = 3 := by
  cases G with
  | cyclic m hm =>
    simp [curlMultNeg, ADESubgroup.invDim, cyclicInvDim_zero]
  | binaryDihedral n hn =>
    simp [curlMultNeg, ADESubgroup.invDim, binaryDihedralInvDim]
  | binaryTetrahedral => decide
  | binaryOctahedral => decide
  | binaryIcosahedral => decide

theorem chiral_gap_iff_nonCyclic (G : ADESubgroup) :
    curlMultPos G 0 = 0 ↔ G.isNonCyclic := by
  cases G with
  | cyclic m hm =>
    simp only [curlMultPos, ADESubgroup.invDim, ADESubgroup.isNonCyclic, Nat.zero_add, one_mul, iff_false]
    exact Nat.ne_of_gt (cyclicInvDim_two_pos m)
  | binaryDihedral n hn =>
    have hdiv : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
    simp [curlMultPos, ADESubgroup.invDim, ADESubgroup.isNonCyclic, binaryDihedralInvDim, hdiv]
  | binaryTetrahedral =>
    simp [ADESubgroup.isNonCyclic]; decide
  | binaryOctahedral =>
    simp [ADESubgroup.isNonCyclic]; decide
  | binaryIcosahedral =>
    simp [ADESubgroup.isNonCyclic]; decide

theorem binaryDihedral_first_pos_mult_bifurcation :
    curlMultPos (.binaryDihedral 2 (by decide)) 2 = 6 ∧
      ∀ n (hn : 3 ≤ n), curlMultPos (.binaryDihedral n (by omega)) 2 = 3 := by
  constructor
  · decide
  · intro n hn
    have hdiv : 2 / n = 0 := Nat.div_eq_of_lt (by omega)
    simp [curlMultPos, ADESubgroup.invDim, binaryDihedralInvDim, hdiv]

theorem firstPosCurlEig_is_minimal (G : ADESubgroup) :
    0 < curlMultPos G (firstPosCurlEig G - 2) ∧
      ∀ k : ℕ, k + 2 < firstPosCurlEig G → curlMultPos G k = 0 := by
  cases G with
  | cyclic m hm =>
    refine ⟨?_, ?_⟩
    · simp only [firstPosCurlEig, Nat.sub_self, curlMultPos, ADESubgroup.invDim, Nat.zero_add, one_mul]
      exact cyclicInvDim_two_pos m
    · intro k hk; simp [firstPosCurlEig] at hk
  | binaryDihedral n hn =>
    refine ⟨?_, ?_⟩
    · simp only [firstPosCurlEig, show 4 - 2 = 2 by decide, curlMultPos, ADESubgroup.invDim, binaryDihedralInvDim]
      norm_num
    · intro k hk
      simp only [firstPosCurlEig] at hk
      match k with
      | 0 =>
        have hdiv : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
        simp [curlMultPos, ADESubgroup.invDim, binaryDihedralInvDim, hdiv]
      | 1 => simp [curlMultPos, ADESubgroup.invDim, binaryDihedralInvDim]
      | k + 2 => omega
  | binaryTetrahedral =>
    refine ⟨by decide, ?_⟩
    intro k hk
    simp only [firstPosCurlEig] at hk
    match k with
    | 0 | 1 | 2 | 3 => decide
    | k + 4 => omega
  | binaryOctahedral =>
    refine ⟨by decide, ?_⟩
    intro k hk
    simp only [firstPosCurlEig] at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | k + 6 => omega
  | binaryIcosahedral =>
    refine ⟨by decide, ?_⟩
    intro k hk
    simp only [firstPosCurlEig] at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | k + 10 => omega

theorem poincare_unique_max_firstPosCurlEig_and_modes :
    (∀ G : ADESubgroup, firstPosCurlEig G ≤ 12) ∧
    (∀ G : ADESubgroup, firstPosCurlEig G = 12 ↔ G = .binaryIcosahedral) ∧
    curlMultNeg .binaryIcosahedral 0 = 3 ∧
    curlMultPos .binaryIcosahedral 10 = 11 ∧
    curlMultNeg .binaryIcosahedral 12 = 15 ∧
    curlMultPos .binaryIcosahedral 18 = 19 ∧
    curlMultNeg .binaryIcosahedral 20 = 23 ∧
    12 * (12 + 2) = 168 ∧
    scalarMult .binaryIcosahedral 12 = 13 ∧
    (∀ r : ℕ, 0 < r → r < 12 → scalarMult .binaryIcosahedral r = 0) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro G; cases G <;> simp [firstPosCurlEig]
  · intro G; cases G <;> simp [firstPosCurlEig]
  · intro r hr1 hr2
    match r with
    | 0 => omega
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | r + 12 => omega

end PhysicsLab.EMGeometry.EM004a
