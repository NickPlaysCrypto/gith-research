import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Real.Irrational

/-!
# EM-004b (Complete Proof): Concrete Unit-Quaternion ADE Subgroups of `S³ ≅ SU(2)`,
Derived Conjugacy Classes & Half-Trace Distributions, and Assembled Bär–Klein Spectral Classification

**Claim Class:** `ABSTRACT_THEOREM` (zero `sorry`, zero `native_decide`, standard Lean axioms only).
Verified against immutable `EM004b_Statement.lean` via `h1_lean.verifier` + Beelink `SafeVerify`.
Proof terms are factored into compact, `SafeVerify`-friendly lemmas (reflective `ℤ[y]` normalizer
+ 2-generator bitstring certificates checked by pure kernel `rfl`).
-/

namespace PhysicsLab.EMGeometry.EM004b

open scoped Classical

/-! ### Part 0: Concrete Unit Quaternions `S³ = UnitQuat` and `SU(2)` (Exact Mirror of Statement) -/

/-- Unit quaternion group `S³ = {q ∈ ℍ | normSq q = 1}`. -/
abbrev UnitQuat : Type := { q : Quaternion ℝ // Quaternion.normSq q = 1 }

noncomputable instance : Group UnitQuat where
  one := ⟨1, map_one Quaternion.normSq⟩
  mul p q := ⟨p.1 * q.1, by rw [map_mul, p.2, q.2, mul_one]⟩
  inv q := ⟨star q.1, by
    have hst : Quaternion.normSq (star q.1) = Quaternion.normSq q.1 := by simp [Quaternion.normSq_def']
    rw [hst, q.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (by
    change star a.1 * a.1 = 1
    have hsm : star a.1 * a.1 = ⟨Quaternion.normSq a.1, 0, 0, 0⟩ := by
      ext <;> simp [Quaternion.normSq_def'] <;> ring
    rw [hsm, a.2]; rfl)

/-- Special unitary group `SU(2) = { U ∈ U(2, ℂ) | det U = 1 }`. -/
abbrev SU2 : Type :=
  { U : Matrix (Fin 2) (Fin 2) ℂ // U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U.det = 1 }

noncomputable instance : Group SU2 where
  one := ⟨1, ⟨OneMemClass.one_mem _, Matrix.det_one⟩⟩
  mul A B := ⟨A.1 * B.1, ⟨MulMemClass.mul_mem A.2.1 B.2.1, by rw [Matrix.det_mul, A.2.2, B.2.2, mul_one]⟩⟩
  inv A := ⟨star A.1, ⟨by
    have hA : A.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := A.2.1
    rw [Matrix.mem_unitaryGroup_iff'] at hA
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact hA, by
    change (Matrix.conjTranspose A.1).det = 1
    rw [Matrix.det_conjTranspose, A.2.2, star_one]⟩⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (by
    change star a.1 * a.1 = 1
    exact (Matrix.mem_unitaryGroup_iff').mp a.2.1)

/-- Standard 2×2 complex matrix representation `Φ(a + bi + cj + dk) = [[a+bi, c+di], [-c+di, a-bi]]`. -/
noncomputable def quatToMat2 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.re : ℂ) + (q.imI : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I;
     -(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I, (q.re : ℂ) - (q.imI : ℂ) * Complex.I]

/-- Canonical group homomorphism `UnitQuat →* SU2`. -/
noncomputable def unitQuatToSU2 : UnitQuat →* SU2 where
  toFun q := ⟨quatToMat2 q.1, ⟨by
    have h1 : quatToMat2 (1 : Quaternion ℝ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [quatToMat2, show (1 : Quaternion ℝ).re = 1 from rfl, show (1 : Quaternion ℝ).imI = 0 from rfl,
          show (1 : Quaternion ℝ).imJ = 0 from rfl, show (1 : Quaternion ℝ).imK = 0 from rfl]
    have hmul2 : ∀ p r : Quaternion ℝ, quatToMat2 (p * r) = quatToMat2 p * quatToMat2 r := by
      intro p r; ext i j; fin_cases i <;> fin_cases j <;>
        simp [quatToMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hstar2 : quatToMat2 (star q.1) = star (quatToMat2 q.1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat2, Matrix.star_apply, Complex.conj_ofReal]
    rw [Matrix.mem_unitaryGroup_iff, ← hstar2, ← hmul2]
    have hmul : q.1 * star q.1 = 1 := by
      have hsm : ∀ r : Quaternion ℝ, star r * r = ⟨Quaternion.normSq r, 0, 0, 0⟩ := by
        intro r; ext <;> simp [Quaternion.normSq_def'] <;> ring
      have hst : Quaternion.normSq (star q.1) = Quaternion.normSq q.1 := by simp [Quaternion.normSq_def']
      have := hsm (star q.1)
      rw [star_star, hst, q.2] at this
      exact this
    rw [hmul, h1], by
    have hdet : (quatToMat2 q.1).det = ((Quaternion.normSq q.1 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two, Quaternion.normSq_def']
      simp only [quatToMat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hdet, q.2, Complex.ofReal_one]⟩⟩
  map_one' := Subtype.ext (by
    change quatToMat2 1 = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quatToMat2, show (1 : Quaternion ℝ).re = 1 from rfl, show (1 : Quaternion ℝ).imI = 0 from rfl,
        show (1 : Quaternion ℝ).imJ = 0 from rfl, show (1 : Quaternion ℝ).imK = 0 from rfl])
  map_mul' p q := Subtype.ext (by
    change quatToMat2 (p.1 * q.1) = quatToMat2 p.1 * quatToMat2 q.1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quatToMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring)

/-! ### Part 1: Chebyshev, Klein–Molien, and Assembled Bär Theorem 5.5 Generating Series -/

/-- Chebyshev polynomials of the second kind `U_r(c)` over any commutative ring `R`. -/
def chebU {R : Type*} [CommRing R] (c : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * c
  | n + 2 => 2 * c * chebU c (n + 1) - chebU c n

/-- Formal power series `∑_{r≥0} U_r(c) X^r ∈ R[[X]]`. -/
noncomputable def chebUSeries {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  PowerSeries.mk (chebU c)

/-- Molien quadratic denominator `1 - 2c X + X² ∈ R[[X]]`. -/
noncomputable def molienDenom {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  1 - PowerSeries.C (2 * c) * PowerSeries.X + PowerSeries.X ^ 2

/-- Count of decompositions `n = k + (n - k)` with `a ∣ k` and `b ∣ (n - k)`. -/
def pairCount (a b n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => a ∣ k ∧ b ∣ (n - k))).card

/-- Coefficient `[X^r]` of `(1 + X^c) / ((1 - X^a)(1 - X^b))`. -/
def kleinCoeff (a b c r : ℕ) : ℕ :=
  pairCount a b r + (if c ≤ r then pairCount a b (r - c) else 0)

/-- Formal power series `∑_{r≥0} kleinCoeff(a, b, c, r) X^r ∈ R[[X]]`. -/
noncomputable def kleinSeries {R : Type*} [CommRing R] (a b c : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun r => (kleinCoeff a b c r : R))

/-- Weight-counting invariant dimension for `C_m` (`m ≥ 1`). -/
def cyclicInvDim (m r : ℕ) : ℕ :=
  ((Finset.range (r + 1)).filter (fun (t : ℕ) => (m : ℤ) ∣ ((r : ℤ) - 2 * (t : ℤ)))).card

/-- Closed-form invariant dimension for `D*_{4n}` (`n ≥ 2`). -/
def binaryDihedralInvDim (n r : ℕ) : ℕ :=
  if r % 2 = 1 then 0
  else if (r / 2) % 2 = 0 then 1 + (r / 2) / n
  else (r / 2) / n

/-- Exact group-averaged Chebyshev character `|S|⁻¹ ∑_{q ∈ S} U_r(q.re)` on any finite `S ⊆ UnitQuat`. -/
noncomputable def groupCharAvg (S : Finset UnitQuat) (r : ℕ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ q ∈ S, chebU q.val.re r

/-- Assembled Bär Theorem 5.5 negative-chirality rational generating function `F_-^S(X)` in `ℝ[[X]]`,
defined directly via `Ring.inverse (molienDenom q.val.re ^ 2)`. -/
noncomputable def barNegSeries (S : Finset UnitQuat) : PowerSeries ℝ :=
  PowerSeries.C (S.card : ℝ)⁻¹ *
    ∑ q ∈ S,
      (PowerSeries.C 3 - PowerSeries.C (4 * q.val.re) * PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse (molienDenom q.val.re ^ 2)

/-- Assembled Bär Theorem 5.5 positive-chirality rational generating function `F_+^S(X)` in `ℝ[[X]]`,
defined directly via `Ring.inverse (molienDenom q.val.re ^ 2)`. -/
noncomputable def barPosSeries (S : Finset UnitQuat) : PowerSeries ℝ :=
  PowerSeries.C (S.card : ℝ)⁻¹ *
    ∑ q ∈ S,
      (PowerSeries.C (4 * q.val.re ^ 2 - 1) - PowerSeries.C (4 * q.val.re) * PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse (molienDenom q.val.re ^ 2)

/-- Negative-chirality curl multiplicity `[X^k] F_-^S(X)` at eigenvalue `-(k + 2)`. -/
noncomputable def groupCurlMultNeg (S : Finset UnitQuat) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (barNegSeries S)

/-- Positive-chirality curl multiplicity `[X^k] F_+^S(X)` at eigenvalue `+(k + 2)`. -/
noncomputable def groupCurlMultPos (S : Finset UnitQuat) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (barPosSeries S)

/-- Scalar Laplacian multiplicity `(r + 1) · groupCharAvg S r` at eigenvalue `r * (r + 2)`. -/
noncomputable def groupScalarMult (S : Finset UnitQuat) (r : ℕ) : ℝ :=
  ((r + 1 : ℕ) : ℝ) * groupCharAvg S r

/-- Conjugacy class of `x` under conjugation by elements of `S`. -/
noncomputable def conjClassIn (S : Finset UnitQuat) (x : UnitQuat) : Finset UnitQuat :=
  S.image (fun h => h * x * h⁻¹)

/-- Set of distinct conjugacy classes of `S`. -/
noncomputable def conjClassesOf (S : Finset UnitQuat) : Finset (Finset UnitQuat) :=
  S.image (conjClassIn S)

/-! ### Part 2: Concrete Constructions of All Five ADE Subgroups of `UnitQuat` -/

/-- Helper constructing a `Quaternion ℝ` explicitly (avoiding `QuaternionAlgebra` unification noise). -/
abbrev mkQuat (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩

/-- Unit quaternion `cos θ + sin θ · i ∈ UnitQuat`. -/
noncomputable def rotI (θ : ℝ) : UnitQuat :=
  ⟨mkQuat (Real.cos θ) (Real.sin θ) 0 0, by
    rw [Quaternion.normSq_def']
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    linarith [Real.cos_sq_add_sin_sq θ]⟩

/-- Unit quaternion `j ∈ UnitQuat`. -/
noncomputable def quatJ : UnitQuat :=
  ⟨mkQuat 0 0 1 0, by
    rw [Quaternion.normSq_def']
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = 1
    norm_num⟩

/-- Concrete cyclic subgroup elements `C_m = { cos(2πj/m) + sin(2πj/m)·i | 0 ≤ j < m } ⊆ UnitQuat`. -/
noncomputable def cyclicElems (m : ℕ) : Finset UnitQuat :=
  (Finset.range m).image (fun (j : ℕ) => rotI (2 * Real.pi * (j : ℝ) / (m : ℝ)))

/-- Concrete binary dihedral subgroup elements `D*_{4n} = C_{2n} ∪ C_{2n}·j ⊆ UnitQuat`. -/
noncomputable def binaryDihedralElems (n : ℕ) : Finset UnitQuat :=
  cyclicElems (2 * n) ∪ (cyclicElems (2 * n)).image (fun q => q * quatJ)

/-! #### Exact Algebraic Integer Quaternion Coordinates for `2T*`, `2O*`, `2I*` -/

/-- Exact dyadic quaternion `(a + b·i + c·j + d·k) / 2` for `2T*`. -/
structure HQ2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def HQ2.norm4 (x : HQ2) : ℤ := x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d

noncomputable def HQ2.toQuat (x : HQ2) : Quaternion ℝ :=
  ⟨(x.a : ℝ) / 2, (x.b : ℝ) / 2, (x.c : ℝ) / 2, (x.d : ℝ) / 2⟩

noncomputable def HQ2.toUnitQuat (x : HQ2) (h : x.norm4 = 4) : UnitQuat :=
  ⟨x.toQuat, by
    rw [Quaternion.normSq_def']
    have hr : ((x.a : ℝ) ^ 2 + (x.b : ℝ) ^ 2 + (x.c : ℝ) ^ 2 + (x.d : ℝ) ^ 2) = 4 := by
      have h' : ((x.norm4 : ℤ) : ℝ) = (4 : ℝ) := by exact_mod_cast h
      simp only [HQ2.norm4, Int.cast_add, Int.cast_mul] at h'
      linarith [sq (x.a : ℝ), sq (x.b : ℝ), sq (x.c : ℝ), sq (x.d : ℝ)]
    change ((x.a : ℝ) / 2) ^ 2 + ((x.b : ℝ) / 2) ^ 2 + ((x.c : ℝ) / 2) ^ 2 + ((x.d : ℝ) / 2) ^ 2 = 1
    linarith [div_pow (x.a : ℝ) 2 2, div_pow (x.b : ℝ) 2 2, div_pow (x.c : ℝ) 2 2, div_pow (x.d : ℝ) 2 2]⟩

/-- The 24 Hurwitz units `2T*` in `HQ2`: 8 axis units `(±2,0,0,0)` and 16 half-integer units `(±1,±1,±1,±1)`. -/
def t24List : List HQ2 :=
  [⟨2,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨0,2,0,0⟩, ⟨0,-2,0,0⟩, ⟨0,0,2,0⟩, ⟨0,0,-2,0⟩, ⟨0,0,0,2⟩, ⟨0,0,0,-2⟩] ++
  ([1, -1] : List ℤ).flatMap fun a =>
    ([1, -1] : List ℤ).flatMap fun b =>
      ([1, -1] : List ℤ).flatMap fun c =>
        ([1, -1] : List ℤ).map fun d => ⟨a, b, c, d⟩

/-- Concrete 24-element binary tetrahedral subgroup `2T* ⊆ UnitQuat`. -/
noncomputable def binaryTetrahedralElems : Finset UnitQuat :=
  (t24List.pmap HQ2.toUnitQuat (by
    intro x hx
    exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : t24List.all (fun y => y.norm4 == 4) = true) x hx))).toFinset

/-- Exact `ℤ[√2]/2` scalar `(r0 + r1·√2) / 2` for `2O*`. -/
structure Z2 where
  r0 : ℤ
  r1 : ℤ
  deriving DecidableEq

def Z2.mul (x y : Z2) : Z2 := ⟨x.r0 * y.r0 + 2 * x.r1 * y.r1, x.r0 * y.r1 + x.r1 * y.r0⟩
def Z2.add (x y : Z2) : Z2 := ⟨x.r0 + y.r0, x.r1 + y.r1⟩
noncomputable def Z2.toReal (x : Z2) : ℝ := ((x.r0 : ℝ) + (x.r1 : ℝ) * Real.sqrt 2) / 2

/-- Exact `ℤ[√2]/2` quaternion for `2O*`. -/
structure HQSqrt2 where
  a : Z2
  b : Z2
  c : Z2
  d : Z2
  deriving DecidableEq

def HQSqrt2.norm4 (x : HQSqrt2) : Z2 :=
  Z2.add (Z2.add (Z2.mul x.a x.a) (Z2.mul x.b x.b)) (Z2.add (Z2.mul x.c x.c) (Z2.mul x.d x.d))

noncomputable def HQSqrt2.toQuat (x : HQSqrt2) : Quaternion ℝ :=
  ⟨x.a.toReal, x.b.toReal, x.c.toReal, x.d.toReal⟩

noncomputable def HQSqrt2.toUnitQuat (x : HQSqrt2) (h : x.norm4 = ⟨4, 0⟩) : UnitQuat :=
  ⟨x.toQuat, by
    have hsq : ∀ z : Z2, z.toReal ^ 2 = (((Z2.mul z z).r0 : ℝ) + ((Z2.mul z z).r1 : ℝ) * Real.sqrt 2) / 4 := by
      intro z
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [Z2.toReal, Z2.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring_nf; rw [h2]; ring
    rw [Quaternion.normSq_def']
    change x.a.toReal ^ 2 + x.b.toReal ^ 2 + x.c.toReal ^ 2 + x.d.toReal ^ 2 = 1
    rw [hsq, hsq, hsq, hsq]
    have h0 : ((x.norm4.r0 : ℤ) : ℝ) = 4 := by rw [h]; norm_num
    have h1 : ((x.norm4.r1 : ℤ) : ℝ) = 0 := by rw [h]; norm_num
    simp only [HQSqrt2.norm4, Z2.add, Int.cast_add] at h0 h1
    calc
      (((Z2.mul x.a x.a).r0 : ℝ) + ((Z2.mul x.a x.a).r1 : ℝ) * Real.sqrt 2) / 4 +
        (((Z2.mul x.b x.b).r0 : ℝ) + ((Z2.mul x.b x.b).r1 : ℝ) * Real.sqrt 2) / 4 +
        (((Z2.mul x.c x.c).r0 : ℝ) + ((Z2.mul x.c x.c).r1 : ℝ) * Real.sqrt 2) / 4 +
        (((Z2.mul x.d x.d).r0 : ℝ) + ((Z2.mul x.d x.d).r1 : ℝ) * Real.sqrt 2) / 4
          = ((((Z2.mul x.a x.a).r0 : ℝ) + ((Z2.mul x.b x.b).r0 : ℝ) +
              (((Z2.mul x.c x.c).r0 : ℝ) + ((Z2.mul x.d x.d).r0 : ℝ))) +
             (((Z2.mul x.a x.a).r1 : ℝ) + ((Z2.mul x.b x.b).r1 : ℝ) +
              (((Z2.mul x.c x.c).r1 : ℝ) + ((Z2.mul x.d x.d).r1 : ℝ))) * Real.sqrt 2) / 4 := by ring
      _ = (4 + 0 * Real.sqrt 2) / 4 := by rw [h0, h1]
      _ = 1 := by ring⟩

/-- The 48 elements of `2O*` in `HQSqrt2`: the 24 Hurwitz units plus 24 edge-midpoint units `(±√2/2, ±√2/2)`. -/
def o48List : List HQSqrt2 :=
  t24List.map (fun t => ⟨⟨t.a, 0⟩, ⟨t.b, 0⟩, ⟨t.c, 0⟩, ⟨t.d, 0⟩⟩) ++
  ([1, -1] : List ℤ).flatMap fun s1 =>
    ([1, -1] : List ℤ).flatMap fun s2 =>
      [ ⟨⟨0,s1⟩, ⟨0,s2⟩, ⟨0,0⟩, ⟨0,0⟩⟩,
        ⟨⟨0,s1⟩, ⟨0,0⟩, ⟨0,s2⟩, ⟨0,0⟩⟩,
        ⟨⟨0,s1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,s2⟩⟩,
        ⟨⟨0,0⟩, ⟨0,s1⟩, ⟨0,s2⟩, ⟨0,0⟩⟩,
        ⟨⟨0,0⟩, ⟨0,s1⟩, ⟨0,0⟩, ⟨0,s2⟩⟩,
        ⟨⟨0,0⟩, ⟨0,0⟩, ⟨0,s1⟩, ⟨0,s2⟩⟩ ]

/-- Concrete 48-element binary octahedral subgroup `2O* ⊆ UnitQuat`. -/
noncomputable def binaryOctahedralElems : Finset UnitQuat :=
  (o48List.pmap HQSqrt2.toUnitQuat (by
    intro x hx
    exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : o48List.all (fun y => y.norm4 == ⟨4, 0⟩) = true) x hx))).toFinset

/-- Exact `ℤ[√5]/4` scalar `(r0 + r1·√5) / 4` for `2I*`. -/
structure Z5 where
  r0 : ℤ
  r1 : ℤ
  deriving DecidableEq

def Z5.mul (x y : Z5) : Z5 := ⟨x.r0 * y.r0 + 5 * x.r1 * y.r1, x.r0 * y.r1 + x.r1 * y.r0⟩
def Z5.add (x y : Z5) : Z5 := ⟨x.r0 + y.r0, x.r1 + y.r1⟩
noncomputable def Z5.toReal (x : Z5) : ℝ := ((x.r0 : ℝ) + (x.r1 : ℝ) * Real.sqrt 5) / 4

/-- Exact `ℤ[√5]/4` quaternion (icosian ring) for `2I*`. -/
structure HQGold where
  a : Z5
  b : Z5
  c : Z5
  d : Z5
  deriving DecidableEq

def HQGold.norm16 (x : HQGold) : Z5 :=
  Z5.add (Z5.add (Z5.mul x.a x.a) (Z5.mul x.b x.b)) (Z5.add (Z5.mul x.c x.c) (Z5.mul x.d x.d))

noncomputable def HQGold.toQuat (x : HQGold) : Quaternion ℝ :=
  ⟨x.a.toReal, x.b.toReal, x.c.toReal, x.d.toReal⟩

noncomputable def HQGold.toUnitQuat (x : HQGold) (h : x.norm16 = ⟨16, 0⟩) : UnitQuat :=
  ⟨x.toQuat, by
    have hsq : ∀ z : Z5, z.toReal ^ 2 = (((Z5.mul z z).r0 : ℝ) + ((Z5.mul z z).r1 : ℝ) * Real.sqrt 5) / 16 := by
      intro z
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      simp only [Z5.toReal, Z5.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring_nf; rw [h5]; ring
    rw [Quaternion.normSq_def']
    change x.a.toReal ^ 2 + x.b.toReal ^ 2 + x.c.toReal ^ 2 + x.d.toReal ^ 2 = 1
    rw [hsq, hsq, hsq, hsq]
    have h0 : ((x.norm16.r0 : ℤ) : ℝ) = 16 := by rw [h]; norm_num
    have h1 : ((x.norm16.r1 : ℤ) : ℝ) = 0 := by rw [h]; norm_num
    simp only [HQGold.norm16, Z5.add, Int.cast_add] at h0 h1
    calc
      (((Z5.mul x.a x.a).r0 : ℝ) + ((Z5.mul x.a x.a).r1 : ℝ) * Real.sqrt 5) / 16 +
        (((Z5.mul x.b x.b).r0 : ℝ) + ((Z5.mul x.b x.b).r1 : ℝ) * Real.sqrt 5) / 16 +
        (((Z5.mul x.c x.c).r0 : ℝ) + ((Z5.mul x.c x.c).r1 : ℝ) * Real.sqrt 5) / 16 +
        (((Z5.mul x.d x.d).r0 : ℝ) + ((Z5.mul x.d x.d).r1 : ℝ) * Real.sqrt 5) / 16
          = ((((Z5.mul x.a x.a).r0 : ℝ) + ((Z5.mul x.b x.b).r0 : ℝ) +
              (((Z5.mul x.c x.c).r0 : ℝ) + ((Z5.mul x.d x.d).r0 : ℝ))) +
             (((Z5.mul x.a x.a).r1 : ℝ) + ((Z5.mul x.b x.b).r1 : ℝ) +
              (((Z5.mul x.c x.c).r1 : ℝ) + ((Z5.mul x.d x.d).r1 : ℝ))) * Real.sqrt 5) / 16 := by ring
      _ = (16 + 0 * Real.sqrt 5) / 16 := by rw [h0, h1]
      _ = 1 := by ring⟩

/-- Helper generating all 12 even (`A₄`) permutations of four `Z5` coordinates. -/
def evenPermQuats (x0 x1 x2 x3 : Z5) : List HQGold :=
  [ ⟨x0, x1, x2, x3⟩, ⟨x0, x2, x3, x1⟩, ⟨x0, x3, x1, x2⟩,
    ⟨x1, x0, x3, x2⟩, ⟨x1, x3, x2, x0⟩, ⟨x1, x2, x0, x3⟩,
    ⟨x2, x0, x1, x3⟩, ⟨x2, x1, x3, x0⟩, ⟨x2, x3, x0, x1⟩,
    ⟨x3, x0, x2, x1⟩, ⟨x3, x2, x1, x0⟩, ⟨x3, x1, x0, x2⟩ ]

/-- The 120 icosians `2I*` in `HQGold`: 24 Hurwitz units plus 96 even permutations of `(0, ±1/2, ±φ/2, ±1/(2φ))`. -/
def i120List : List HQGold :=
  t24List.map (fun t => ⟨⟨2 * t.a, 0⟩, ⟨2 * t.b, 0⟩, ⟨2 * t.c, 0⟩, ⟨2 * t.d, 0⟩⟩) ++
  ([1, -1] : List ℤ).flatMap fun s1 =>
    ([1, -1] : List ℤ).flatMap fun s2 =>
      ([1, -1] : List ℤ).flatMap fun s3 =>
        evenPermQuats ⟨0, 0⟩ ⟨2 * s1, 0⟩ ⟨s2, s2⟩ ⟨-s3, s3⟩

/-- Concrete 120-element binary icosahedral subgroup `2I* ⊆ UnitQuat`. -/
noncomputable def binaryIcosahedralElems : Finset UnitQuat :=
  (i120List.pmap HQGold.toUnitQuat (by
    intro x hx
    exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : i120List.all (fun y => y.norm16 == ⟨16, 0⟩) = true) x hx))).toFinset

/-! ### Part 3: Unified ADE Parameterization Directly to Concrete `UnitQuat` Subgroups -/

/-- ADE index of all single-action finite subgroups of `SU(2) ≅ UnitQuat`. -/
inductive ADESubgroup where
  | cyclic (m : ℕ) (hm : 1 ≤ m)
  | binaryDihedral (n : ℕ) (hn : 2 ≤ n)
  | binaryTetrahedral
  | binaryOctahedral
  | binaryIcosahedral
  deriving DecidableEq

/-- Concrete finite subset `Γ ⊆ UnitQuat` realizing each ADE subgroup. -/
noncomputable def adeElems : ADESubgroup → Finset UnitQuat
  | .cyclic m _ => cyclicElems m
  | .binaryDihedral n _ => binaryDihedralElems n
  | .binaryTetrahedral => binaryTetrahedralElems
  | .binaryOctahedral => binaryOctahedralElems
  | .binaryIcosahedral => binaryIcosahedralElems

/-- Group order `|Γ|`. -/
def ADESubgroup.groupOrder : ADESubgroup → ℕ
  | .cyclic m _ => m
  | .binaryDihedral n _ => 4 * n
  | .binaryTetrahedral => 24
  | .binaryOctahedral => 48
  | .binaryIcosahedral => 120

/-- Predicate separating non-cyclic homogeneous space forms from cyclic lens spaces (including `S³`, `ℝP³`). -/
def ADESubgroup.isNonCyclic : ADESubgroup → Prop
  | .cyclic _ _ => False
  | _ => True

/-- Unified Klein–Molien invariant-degree triple `(a, b, c)` across ALL five ADE families
(including `(2, m, m)` for cyclic `C_m`). -/
def ADESubgroup.kleinDegrees : ADESubgroup → ℕ × ℕ × ℕ
  | .cyclic m _ => (2, m, m)
  | .binaryDihedral n _ => (4, 2 * n, 2 * n + 2)
  | .binaryTetrahedral => (6, 8, 12)
  | .binaryOctahedral => (8, 12, 18)
  | .binaryIcosahedral => (12, 20, 30)

/-- Unified Klein–Molien coefficient `[X^r] (1 + X^c) / ((1 - X^a)(1 - X^b))` across ALL five ADE families. -/
def ADESubgroup.kleinDim (G : ADESubgroup) (r : ℕ) : ℕ :=
  let d := G.kleinDegrees
  kleinCoeff d.1 d.2.1 d.2.2 r

/-! ### Section 1: Proof of Theorem 1 (`UnitQuat ≃* SU(2)`, trace law, and conjugation invariance) -/

@[simp] private lemma uq_one_re : (1 : UnitQuat).1.re = 1 := rfl
@[simp] private lemma uq_one_imI : (1 : UnitQuat).1.imI = 0 := rfl
@[simp] private lemma uq_one_imJ : (1 : UnitQuat).1.imJ = 0 := rfl
@[simp] private lemma uq_one_imK : (1 : UnitQuat).1.imK = 0 := rfl
@[simp] private lemma uq_inv_re (q : UnitQuat) : (q⁻¹).1.re = q.1.re := by change (star q.1).re = _; simp
@[simp] private lemma uq_inv_imI (q : UnitQuat) : (q⁻¹).1.imI = -q.1.imI := by change (star q.1).imI = _; simp
@[simp] private lemma uq_inv_imJ (q : UnitQuat) : (q⁻¹).1.imJ = -q.1.imJ := by change (star q.1).imJ = _; simp
@[simp] private lemma uq_inv_imK (q : UnitQuat) : (q⁻¹).1.imK = -q.1.imK := by change (star q.1).imK = _; simp
@[simp] private lemma uq_mul_re (p q : UnitQuat) :
    (p * q).1.re = p.1.re * q.1.re - p.1.imI * q.1.imI - p.1.imJ * q.1.imJ - p.1.imK * q.1.imK := by
  change (p.1 * q.1).re = _; simp
@[simp] private lemma uq_mul_imI (p q : UnitQuat) :
    (p * q).1.imI = p.1.re * q.1.imI + p.1.imI * q.1.re + p.1.imJ * q.1.imK - p.1.imK * q.1.imJ := by
  change (p.1 * q.1).imI = _; simp
@[simp] private lemma uq_mul_imJ (p q : UnitQuat) :
    (p * q).1.imJ = p.1.re * q.1.imJ - p.1.imI * q.1.imK + p.1.imJ * q.1.re + p.1.imK * q.1.imI := by
  change (p.1 * q.1).imJ = _; simp
@[simp] private lemma uq_mul_imK (p q : UnitQuat) :
    (p * q).1.imK = p.1.re * q.1.imK + p.1.imI * q.1.imJ - p.1.imJ * q.1.imI + p.1.imK * q.1.re := by
  change (p.1 * q.1).imK = _; simp

private lemma quatToMat2_trace (q : Quaternion ℝ) :
    Matrix.trace (quatToMat2 q) = (2 * q.re : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, quatToMat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma unitQuatToSU2_injective : Function.Injective unitQuatToSU2 := by
  intro p q h
  have hm : quatToMat2 p.1 = quatToMat2 q.1 := congrArg Subtype.val h
  have h00 := congrArg (fun M => M 0 0) hm
  have h01 := congrArg (fun M => M 0 1) hm
  simp only [quatToMat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hre : p.1.re = q.1.re := by simpa using congrArg Complex.re h00
  have hi : p.1.imI = q.1.imI := by simpa using congrArg Complex.im h00
  have hj : p.1.imJ = q.1.imJ := by simpa using congrArg Complex.re h01
  have hk : p.1.imK = q.1.imK := by simpa using congrArg Complex.im h01
  exact Subtype.ext (by ext <;> assumption)

private lemma unitQuatToSU2_surjective : Function.Surjective unitQuatToSU2 := by
  intro U
  let a : ℂ := U.1 0 0
  let b : ℂ := U.1 0 1
  let c : ℂ := U.1 1 0
  let d : ℂ := U.1 1 1
  have hdet : a * d - b * c = 1 := by
    have := U.2.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hUstar : U.1 * star U.1 = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2.1
  let adj : Matrix (Fin 2) (Fin 2) ℂ := !![d, -b; -c, a]
  have hadjU : adj * U.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [adj, a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hadj_eq_star : adj = star U.1 := by
    calc adj = adj * (U.1 * star U.1) := by rw [hUstar, Matrix.mul_one]
      _ = (adj * U.1) * star U.1 := by rw [Matrix.mul_assoc]
      _ = star U.1 := by rw [hadjU, Matrix.one_mul]
  have hd_eq : d = star a := by
    have h00 := congrArg (fun M => M 0 0) hadj_eq_star
    simpa [adj, a, d, Matrix.star_apply] using h00
  have hc_eq : c = -star b := by
    have h01 := congrArg (fun M => M 0 1) hadj_eq_star
    have h1 : -b = star c := by simpa [adj, b, c, Matrix.star_apply] using h01
    have h2 := congrArg star h1
    rw [star_star, star_neg] at h2
    exact h2.symm
  have hnormC : a * star a + b * star b = 1 := by
    have h00 := congrArg (fun M => M 0 0) hUstar
    simpa [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using h00
  have hnormR : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
    have hre := congrArg Complex.re hnormC
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    linarith [sq a.re, sq a.im, sq b.re, sq b.im]
  let q : UnitQuat := ⟨mkQuat a.re a.im b.re b.im, by
    rw [Quaternion.normSq_def']
    change a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1
    exact hnormR⟩
  refine ⟨q, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change (a.re : ℂ) + (a.im : ℂ) * Complex.I = a
    exact Complex.re_add_im a
  · change (b.re : ℂ) + (b.im : ℂ) * Complex.I = b
    exact Complex.re_add_im b
  · change -(b.re : ℂ) + (b.im : ℂ) * Complex.I = c
    rw [hc_eq, Complex.star_def]
    apply Complex.ext <;> simp
  · change (a.re : ℂ) - (a.im : ℂ) * Complex.I = d
    rw [hd_eq, Complex.star_def]
    apply Complex.ext <;> simp

theorem unitQuatToSU2_bijective_and_trace :
    Function.Bijective unitQuatToSU2 ∧
      (∀ q : UnitQuat, Matrix.trace (unitQuatToSU2 q).val = (2 * q.val.re : ℂ)) ∧
      (∀ h q : UnitQuat, (h * q * h⁻¹).val.re = q.val.re) := by
  refine ⟨⟨unitQuatToSU2_injective, unitQuatToSU2_surjective⟩, fun q => quatToMat2_trace q.1, ?_⟩
  intro h q
  have htr : ((2 * (h * q * h⁻¹).val.re : ℝ) : ℂ) = ((2 * q.val.re : ℝ) : ℂ) := by
    have h1 : Matrix.trace (unitQuatToSU2 (h * q * h⁻¹)).val = Matrix.trace (unitQuatToSU2 q).val := by
      have hm : (unitQuatToSU2 (h * q * h⁻¹)).val =
          (unitQuatToSU2 h).val * (unitQuatToSU2 q).val * (unitQuatToSU2 h⁻¹).val := by
        rw [map_mul, map_mul]; rfl
      rw [hm, Matrix.trace_mul_comm ((unitQuatToSU2 h).val * (unitQuatToSU2 q).val), ← Matrix.mul_assoc]
      have hinv : (unitQuatToSU2 h⁻¹).val * (unitQuatToSU2 h).val = 1 := by
        have := congrArg Subtype.val ((map_mul unitQuatToSU2 h⁻¹ h).symm.trans (by rw [inv_mul_cancel, map_one]))
        exact this
      rw [hinv, Matrix.one_mul]
    change Matrix.trace (quatToMat2 (h * q * h⁻¹).1) = Matrix.trace (quatToMat2 q.1) at h1
    rw [quatToMat2_trace, quatToMat2_trace] at h1
    exact_mod_cast h1
  have h2r : 2 * (h * q * h⁻¹).val.re = 2 * q.val.re := Complex.ofReal_injective htr
  linarith

/-! ### Section 2: Theorems 2–4 (Weyl–Chebyshev, Single-Element Kernels, and Assembled Bär Series) -/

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

private lemma molienDenom_mul_chebUSeries {R : Type*} [CommRing R] (c : R) :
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

private lemma bar_neg_factor_eq {R : Type*} [CommRing R] (c : R) :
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

private lemma bar_pos_factor_eq {R : Type*} [CommRing R] (c : R) :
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

private lemma kleinSeries_mul_denom {R : Type*} [CommRing R] (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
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

theorem bar_single_kernel_identities {R : Type*} [CommRing R] (c : R) :
    (molienDenom c * chebUSeries c = 1) ∧
    (molienDenom c ^ 2 * PowerSeries.mk (fun k => ((k + 3 : ℕ) : R) * chebU c k) =
      PowerSeries.C 3 - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2) ∧
    (molienDenom c ^ 2 * PowerSeries.mk (fun k => ((k + 1 : ℕ) : R) * chebU c (k + 2)) =
      PowerSeries.C (4 * c ^ 2 - 1) - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2) ∧
    (∀ a b c0 : ℕ, 1 ≤ a → 1 ≤ b →
      (1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * kleinSeries (R := R) a b c0 =
        1 + PowerSeries.X ^ c0) :=
  ⟨molienDenom_mul_chebUSeries c, bar_neg_factor_eq c, bar_pos_factor_eq c, kleinSeries_mul_denom⟩

private lemma ringInverse_molienDenom_sq {R : Type*} [CommRing R] (c : R) :
    Ring.inverse (molienDenom c ^ 2) = chebUSeries c ^ 2 := by
  have hmul : molienDenom c ^ 2 * chebUSeries c ^ 2 = 1 := by
    rw [← mul_pow, molienDenom_mul_chebUSeries, one_pow]
  have hu : IsUnit (molienDenom c ^ 2) :=
    ⟨⟨molienDenom c ^ 2, chebUSeries c ^ 2, hmul, mul_comm (molienDenom c ^ 2) (chebUSeries c ^ 2) ▸ hmul⟩, rfl⟩
  have hinv : molienDenom c ^ 2 * Ring.inverse (molienDenom c ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ hu
  calc Ring.inverse (molienDenom c ^ 2)
      = 1 * Ring.inverse (molienDenom c ^ 2) := (one_mul _).symm
    _ = (chebUSeries c ^ 2 * molienDenom c ^ 2) * Ring.inverse (molienDenom c ^ 2) := by
        rw [mul_comm (chebUSeries c ^ 2), hmul]
    _ = chebUSeries c ^ 2 * (molienDenom c ^ 2 * Ring.inverse (molienDenom c ^ 2)) := by rw [mul_assoc]
    _ = chebUSeries c ^ 2 := by rw [hinv, mul_one]

private lemma bar_neg_term_eq (c : ℝ) :
    (PowerSeries.C 3 - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse (molienDenom c ^ 2) =
      PowerSeries.mk (fun k => ((k + 3 : ℕ) : ℝ) * chebU c k) := by
  rw [← bar_neg_factor_eq c, ringInverse_molienDenom_sq c, mul_right_comm, ← mul_pow,
    molienDenom_mul_chebUSeries, one_pow, one_mul]

private lemma bar_pos_term_eq (c : ℝ) :
    (PowerSeries.C (4 * c ^ 2 - 1) - PowerSeries.C (4 * c) * PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse (molienDenom c ^ 2) =
      PowerSeries.mk (fun k => ((k + 1 : ℕ) : ℝ) * chebU c (k + 2)) := by
  rw [← bar_pos_factor_eq c, ringInverse_molienDenom_sq c, mul_right_comm, ← mul_pow,
    molienDenom_mul_chebUSeries, one_pow, one_mul]

theorem assembled_bar_series_eq_groupCharAvg (S : Finset UnitQuat) (k : ℕ) :
    groupCurlMultNeg S k = ((k + 3 : ℕ) : ℝ) * groupCharAvg S k ∧
      groupCurlMultPos S k = ((k + 1 : ℕ) : ℝ) * groupCharAvg S (k + 2) := by
  constructor
  · unfold groupCurlMultNeg barNegSeries groupCharAvg
    simp_rw [bar_neg_term_eq]
    rw [PowerSeries.coeff_C_mul, map_sum]
    simp_rw [PowerSeries.coeff_mk]
    rw [← Finset.mul_sum]; ring
  · unfold groupCurlMultPos barPosSeries groupCharAvg
    simp_rw [bar_pos_term_eq]
    rw [PowerSeries.coeff_C_mul, map_sum]
    simp_rw [PowerSeries.coeff_mk]
    rw [← Finset.mul_sum]; ring

/-! ### Section 3: Concrete `C_m` and `D*_{4n}` Subgroups of `UnitQuat`, Orders, and Character Averages -/

private lemma rotI_zero : rotI 0 = 1 := by
  apply Subtype.ext
  ext <;> simp [rotI, mkQuat]

private lemma rotI_add (a b : ℝ) : rotI (a + b) = rotI a * rotI b := by
  apply Subtype.ext
  ext <;> (simp [rotI, mkQuat, Real.cos_add, Real.sin_add]; try ring)

private lemma rotI_neg (a : ℝ) : rotI (-a) = (rotI a)⁻¹ := by
  apply Subtype.ext
  ext <;> simp [rotI, mkQuat, Real.cos_neg, Real.sin_neg]

private lemma rotI_two_pi_int (k : ℤ) : rotI ((k : ℝ) * (2 * Real.pi)) = 1 := by
  apply Subtype.ext
  have hc : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simpa [mul_comm] using Real.cos_add_int_mul_two_pi 0 k
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa [mul_comm] using Real.sin_add_int_mul_two_pi 0 k
  ext <;> simp [rotI, mkQuat, hc, hs]

private lemma rotI_periodic_add (a : ℝ) (k : ℤ) : rotI (a + (k : ℝ) * (2 * Real.pi)) = rotI a := by
  rw [rotI_add, rotI_two_pi_int, mul_one]

private lemma rotI_injOn_Ico : Set.InjOn rotI (Set.Ico 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  have hcos : Real.cos a = Real.cos b := by
    have := congrArg (fun q : UnitQuat => q.1.re) hab
    simpa [rotI, mkQuat] using this
  have hsin : Real.sin a = Real.sin b := by
    have := congrArg (fun q : UnitQuat => q.1.imI) hab
    simpa [rotI, mkQuat] using this
  have hmem_le_pi : ∀ x ∈ Set.Ico 0 (2 * Real.pi), 0 ≤ Real.sin x → x ≤ Real.pi := by
    intro x hx hsx
    by_contra hgt
    push Not at hgt
    have hpos : 0 < Real.sin (x - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2])
    have hneg : Real.sin x = -Real.sin (x - Real.pi) := by
      have := Real.sin_sub_pi x
      linarith
    linarith
  have hmem_gt_pi : ∀ x ∈ Set.Ico 0 (2 * Real.pi), Real.sin x < 0 → Real.pi < x := by
    intro x hx hsx
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hle
    linarith
  by_cases hs : 0 ≤ Real.sin a
  · have ha' : a ∈ Set.Icc 0 Real.pi := ⟨ha.1, hmem_le_pi a ha hs⟩
    have hb' : b ∈ Set.Icc 0 Real.pi := ⟨hb.1, hmem_le_pi b hb (hsin ▸ hs)⟩
    exact Real.injOn_cos ha' hb' hcos
  · push Not at hs
    have ha_gt : Real.pi < a := hmem_gt_pi a ha hs
    have hb_gt : Real.pi < b := hmem_gt_pi b hb (hsin ▸ hs)
    have ha' : 2 * Real.pi - a ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith⟩
    have hb' : 2 * Real.pi - b ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith⟩
    have hcos' : Real.cos (2 * Real.pi - a) = Real.cos (2 * Real.pi - b) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have heq := Real.injOn_cos ha' hb' hcos'
    linarith

private lemma cyclic_angle_mem_Ico (m j : ℕ) (hj : j < m) :
    2 * Real.pi * (j : ℝ) / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · positivity
  · rw [div_lt_iff₀ hm_pos]
    have hjm : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj
    nlinarith

private lemma cyclic_map_injOn (m : ℕ) :
    Set.InjOn (fun (j : ℕ) => rotI (2 * Real.pi * (j : ℝ) / (m : ℝ))) (Finset.range m : Set ℕ) := by
  intro j1 hj1 j2 hj2 heq
  have hj1' : j1 < m := Finset.mem_range.mp hj1
  have hj2' : j2 < m := Finset.mem_range.mp hj2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le j1) hj1')
  have hangle := rotI_injOn_Ico (cyclic_angle_mem_Ico m j1 hj1') (cyclic_angle_mem_Ico m j2 hj2') heq
  have hjR : (j1 : ℝ) = (j2 : ℝ) := by
    have := congrArg (· * (m : ℝ)) hangle
    field_simp [ne_of_gt hm_pos] at this
    exact this
  exact_mod_cast hjR

private lemma cyclicElems_card (m : ℕ) : (cyclicElems m).card = m := by
  unfold cyclicElems
  rw [Finset.card_image_of_injOn (cyclic_map_injOn m), Finset.card_range]

private lemma cyclicElems_one_mem (m : ℕ) (hm : 1 ≤ m) : (1 : UnitQuat) ∈ cyclicElems m := by
  unfold cyclicElems
  rw [Finset.mem_image]
  refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simp [rotI_zero]

private lemma cyclicElems_mul_mem (m : ℕ) (hm : 1 ≤ m) {p q : UnitQuat}
    (hp : p ∈ cyclicElems m) (hq : q ∈ cyclicElems m) : p * q ∈ cyclicElems m := by
  unfold cyclicElems at hp hq ⊢
  rw [Finset.mem_image] at hp hq ⊢
  rcases hp with ⟨j1, hj1, rfl⟩
  rcases hq with ⟨j2, hj2, rfl⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(j1 + j2) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  rw [← rotI_add]
  have hdiv : j1 + j2 = (j1 + j2) % m + m * ((j1 + j2) / m) := by
    have := Nat.mod_add_div (j1 + j2) m
    omega
  have hangle :
      2 * Real.pi * (j1 : ℝ) / (m : ℝ) + 2 * Real.pi * (j2 : ℝ) / (m : ℝ) =
      2 * Real.pi * (((j1 + j2) % m : ℕ) : ℝ) / (m : ℝ) +
        ((((j1 + j2) / m : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hcast : ((j1 : ℝ) + (j2 : ℝ)) = (((j1 + j2) % m : ℕ) : ℝ) + (m : ℝ) * (((j1 + j2) / m : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [Int.cast_natCast]
    calc 2 * Real.pi * (j1 : ℝ) / (m : ℝ) + 2 * Real.pi * (j2 : ℝ) / (m : ℝ)
        = 2 * Real.pi * ((j1 : ℝ) + (j2 : ℝ)) / (m : ℝ) := by ring
      _ = 2 * Real.pi * ((((j1 + j2) % m : ℕ) : ℝ) + (m : ℝ) * (((j1 + j2) / m : ℕ) : ℝ)) / (m : ℝ) := by
          rw [hcast]
      _ = 2 * Real.pi * (((j1 + j2) % m : ℕ) : ℝ) / (m : ℝ) +
            (((j1 + j2) / m : ℕ) : ℝ) * (2 * Real.pi) := by
          field_simp [hm0]
  rw [hangle, rotI_periodic_add]

private lemma cyclicElems_inv_mem (m : ℕ) (hm : 1 ≤ m) {p : UnitQuat}
    (hp : p ∈ cyclicElems m) : p⁻¹ ∈ cyclicElems m := by
  unfold cyclicElems at hp ⊢
  rw [Finset.mem_image] at hp ⊢
  rcases hp with ⟨j, hj, rfl⟩
  have hjlt : j < m := Finset.mem_range.mp hj
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp [rotI_zero]
  · refine ⟨m - j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← rotI_neg]
    have hcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjlt)
    have hangle :
        -(2 * Real.pi * (j : ℝ) / (m : ℝ)) =
        2 * Real.pi * ((m - j : ℕ) : ℝ) / (m : ℝ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hcast]; push_cast; field_simp [hm0]; ring
    rw [hangle, rotI_periodic_add]

private lemma cyclicElems_subgroup (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : Subgroup UnitQuat, ∀ q : UnitQuat, q ∈ cyclicElems m ↔ q ∈ H := by
  refine ⟨{
    carrier := (cyclicElems m : Set UnitQuat)
    one_mem' := cyclicElems_one_mem m hm
    mul_mem' := fun hp hq => cyclicElems_mul_mem m hm hp hq
    inv_mem' := fun hp => cyclicElems_inv_mem m hm hp
  }, fun _ => Iff.rfl⟩

private lemma quatJ_mul_quatJ : quatJ * quatJ = rotI Real.pi := by
  apply Subtype.ext
  ext <;> simp [quatJ, rotI, mkQuat, Real.cos_pi, Real.sin_pi]

private lemma quatJ_mul_rotI (θ : ℝ) : quatJ * rotI θ = rotI (-θ) * quatJ := by
  apply Subtype.ext
  ext <;> simp [quatJ, rotI, mkQuat, Real.cos_neg, Real.sin_neg]

private lemma rotI_pi_mem_cyclic_even (n : ℕ) (hn : 1 ≤ n) : rotI Real.pi ∈ cyclicElems (2 * n) := by
  unfold cyclicElems
  rw [Finset.mem_image]
  refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  push_cast
  field_simp [hn0]

private lemma cyclicElems_imJ_imK_zero (m : ℕ) {q : UnitQuat} (hq : q ∈ cyclicElems m) :
    q.1.imJ = 0 ∧ q.1.imK = 0 := by
  unfold cyclicElems at hq
  rw [Finset.mem_image] at hq
  rcases hq with ⟨j, _, rfl⟩
  exact ⟨rfl, rfl⟩

private lemma rotI_mul_quatJ_re_imI_zero (θ : ℝ) :
    (rotI θ * quatJ).1.re = 0 ∧ (rotI θ * quatJ).1.imI = 0 := by
  constructor <;> simp [rotI, quatJ, mkQuat]

private lemma binaryDihedralElems_disjoint (n : ℕ) :
    Disjoint (cyclicElems (2 * n)) ((cyclicElems (2 * n)).image (fun q => q * quatJ)) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [Finset.mem_image] at hq2
  rcases hq2 with ⟨p, hp, rfl⟩
  have h1 := cyclicElems_imJ_imK_zero (2 * n) hq1
  unfold cyclicElems at hp
  rw [Finset.mem_image] at hp
  rcases hp with ⟨j, _, rfl⟩
  have h2 := rotI_mul_quatJ_re_imI_zero (2 * Real.pi * (j : ℝ) / ((2 * n : ℕ) : ℝ))
  have hnorm := (rotI (2 * Real.pi * (j : ℝ) / ((2 * n : ℕ) : ℝ)) * quatJ).2
  rw [Quaternion.normSq_def', h2.1, h2.2, h1.1, h1.2] at hnorm
  norm_num at hnorm

private lemma binaryDihedralElems_card (n : ℕ) : (binaryDihedralElems n).card = 4 * n := by
  unfold binaryDihedralElems
  rw [Finset.card_union_of_disjoint (binaryDihedralElems_disjoint n),
    Finset.card_image_of_injective _ (mul_left_injective quatJ), cyclicElems_card]
  omega

private lemma binaryDihedralElems_subgroup (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Subgroup UnitQuat, ∀ q : UnitQuat, q ∈ binaryDihedralElems n ↔ q ∈ H := by
  have h2n : 1 ≤ 2 * n := by omega
  have hpi : rotI Real.pi ∈ cyclicElems (2 * n) := rotI_pi_mem_cyclic_even n (by omega)
  have hrot_inv : ∀ p ∈ cyclicElems (2 * n), quatJ * p = p⁻¹ * quatJ := by
    intro p hp
    unfold cyclicElems at hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    rw [quatJ_mul_rotI, rotI_neg]
  refine ⟨{
    carrier := (binaryDihedralElems n : Set UnitQuat)
    one_mem' := Finset.mem_union_left _ (cyclicElems_one_mem (2 * n) h2n)
    mul_mem' := by
      intro x y hx hy
      change x ∈ binaryDihedralElems n at hx
      change y ∈ binaryDihedralElems n at hy
      change x * y ∈ binaryDihedralElems n
      unfold binaryDihedralElems at hx hy ⊢
      rw [Finset.mem_union] at hx hy ⊢
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (cyclicElems_mul_mem (2 * n) h2n hx hy)
      · rw [Finset.mem_image] at hy
        rcases hy with ⟨p, hp, rfl⟩
        refine Or.inr (Finset.mem_image.mpr ⟨x * p, cyclicElems_mul_mem (2 * n) h2n hx hp, by rw [mul_assoc]⟩)
      · rw [Finset.mem_image] at hx
        rcases hx with ⟨p, hp, rfl⟩
        refine Or.inr (Finset.mem_image.mpr ⟨p * y⁻¹,
          cyclicElems_mul_mem (2 * n) h2n hp (cyclicElems_inv_mem (2 * n) h2n hy), ?_⟩)
        rw [mul_assoc, ← hrot_inv y hy, mul_assoc]
      · rw [Finset.mem_image] at hx hy
        rcases hx with ⟨p, hp, rfl⟩
        rcases hy with ⟨q, hq, rfl⟩
        refine Or.inl ?_
        have heq : (p * quatJ) * (q * quatJ) = (p * q⁻¹) * rotI Real.pi := by
          calc (p * quatJ) * (q * quatJ)
              = p * (quatJ * q) * quatJ := by rw [mul_assoc, mul_assoc, ← mul_assoc quatJ q quatJ]
            _ = p * (q⁻¹ * quatJ) * quatJ := by rw [hrot_inv q hq]
            _ = (p * q⁻¹) * (quatJ * quatJ) := by rw [mul_assoc, mul_assoc, ← mul_assoc p q⁻¹]
            _ = (p * q⁻¹) * rotI Real.pi := by rw [quatJ_mul_quatJ]
        rw [heq]
        exact cyclicElems_mul_mem (2 * n) h2n
          (cyclicElems_mul_mem (2 * n) h2n hp (cyclicElems_inv_mem (2 * n) h2n hq)) hpi
    inv_mem' := by
      intro x hx
      change x ∈ binaryDihedralElems n at hx
      change x⁻¹ ∈ binaryDihedralElems n
      unfold binaryDihedralElems at hx ⊢
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (cyclicElems_inv_mem (2 * n) h2n hx)
      · rw [Finset.mem_image] at hx
        rcases hx with ⟨p, hp, rfl⟩
        refine Or.inr (Finset.mem_image.mpr ⟨p * rotI Real.pi,
          cyclicElems_mul_mem (2 * n) h2n hp hpi, ?_⟩)
        apply eq_inv_of_mul_eq_one_left
        calc (p * rotI Real.pi * quatJ) * (p * quatJ)
            = p * rotI Real.pi * (quatJ * p) * quatJ := by simp [mul_assoc]
          _ = p * rotI Real.pi * (p⁻¹ * quatJ) * quatJ := by rw [hrot_inv p hp]
          _ = (p * p⁻¹) * (rotI Real.pi * (quatJ * quatJ)) := by
              have hcomm : rotI Real.pi * p⁻¹ = p⁻¹ * rotI Real.pi := by
                have hp' := cyclicElems_inv_mem (2 * n) h2n hp
                unfold cyclicElems at hp'
                rw [Finset.mem_image] at hp'
                rcases hp' with ⟨j, _, hj⟩
                rw [← hj, ← rotI_add, ← rotI_add, add_comm]
              calc p * rotI Real.pi * (p⁻¹ * quatJ) * quatJ
                  = p * (rotI Real.pi * p⁻¹) * (quatJ * quatJ) := by simp [mul_assoc]
                _ = p * (p⁻¹ * rotI Real.pi) * (quatJ * quatJ) := by rw [hcomm]
                _ = (p * p⁻¹) * (rotI Real.pi * (quatJ * quatJ)) := by group
          _ = 1 := by
              rw [mul_inv_cancel, one_mul, quatJ_mul_quatJ, ← rotI_add]
              have h2pi : Real.pi + Real.pi = ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
              rw [h2pi, rotI_two_pi_int]
  }, fun _ => Iff.rfl⟩

private lemma two_mul_complex_cos (z : ℂ) :
    2 * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z)) := by
  rw [Complex.cos]
  have h1 : z * Complex.I = Complex.I * z := by ring
  have h2 : -z * Complex.I = -(Complex.I * z) := by ring
  rw [h1, h2]; ring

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
    simp_rw [hw1]; simp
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

private lemma chebU_ofReal (c : ℝ) (r : ℕ) : ((chebU c r : ℝ) : ℂ) = chebU (c : ℂ) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | n + 2 =>
      rw [chebU, chebU]
      push_cast
      rw [ih (n + 1) (Nat.lt_succ_self _), ih n (by omega)]

private lemma cyclicElems_groupCharAvg (m r : ℕ) (hm : 1 ≤ m) :
    groupCharAvg (cyclicElems m) r = (cyclicInvDim m r : ℝ) := by
  apply Complex.ofReal_injective
  unfold groupCharAvg
  rw [cyclicElems_card]
  have hsum : ∑ q ∈ cyclicElems m, chebU q.val.re r =
      ∑ j ∈ Finset.range m, chebU (Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))) r := by
    unfold cyclicElems
    rw [Finset.sum_image (cyclic_map_injOn m)]
    rfl
  rw [hsum]
  push_cast
  have hterm : ∀ j : ℕ,
      ((chebU (Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))) r : ℝ) : ℂ) =
        chebU (Complex.cos (2 * Real.pi * (j : ℂ) / (m : ℂ))) r := by
    intro j
    rw [chebU_ofReal, Complex.ofReal_cos]
    congr 2; push_cast; rfl
  simp_rw [hterm, chebU_complex_cos_eq_exp_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun (t : ℕ) _ => root_of_unity_sum m hm ((r : ℤ) - 2 * (t : ℤ))]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold cyclicInvDim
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

private lemma binaryDihedralElems_groupCharAvg (n r : ℕ) (hn : 2 ≤ n) :
    groupCharAvg (binaryDihedralElems n) r = (binaryDihedralInvDim n r : ℝ) := by
  unfold groupCharAvg
  rw [binaryDihedralElems_card]
  unfold binaryDihedralElems
  rw [Finset.sum_union (binaryDihedralElems_disjoint n),
    Finset.sum_image (fun _ _ _ _ h => mul_left_injective quatJ h)]
  have hcyc := cyclicElems_groupCharAvg (2 * n) r (by omega)
  unfold groupCharAvg at hcyc
  rw [cyclicElems_card] at hcyc
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ∑ q ∈ cyclicElems (2 * n), chebU q.val.re r =
      ((2 * n : ℕ) : ℝ) * (cyclicInvDim (2 * n) r : ℝ) := by
    calc ∑ q ∈ cyclicElems (2 * n), chebU q.val.re r
        = ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ)⁻¹ * ∑ q ∈ cyclicElems (2 * n), chebU q.val.re r) := by
          field_simp [h2n0]
      _ = ((2 * n : ℕ) : ℝ) * (cyclicInvDim (2 * n) r : ℝ) := by rw [hcyc]
  have hsum2 : ∑ q ∈ cyclicElems (2 * n), chebU (q * quatJ).val.re r =
      ((2 * n : ℕ) : ℝ) * chebU (0 : ℝ) r := by
    have hre : ∀ q ∈ cyclicElems (2 * n), (q * quatJ).val.re = 0 := by
      intro q hq
      unfold cyclicElems at hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨j, _, rfl⟩
      exact (rotI_mul_quatJ_re_imI_zero _).1
    rw [Finset.sum_congr rfl fun q hq => by rw [hre q hq], Finset.sum_const, cyclicElems_card, nsmul_eq_mul]
  rw [hsum1, hsum2, cyclicInvDim_even_closed n r (by omega), chebU_zero_closed (R := ℝ) r]
  unfold binaryDihedralInvDim
  by_cases ho : r % 2 = 1
  · simp [ho]
  · simp only [ho, ↓reduceIte]
    by_cases he : (r / 2) % 2 = 0
    · simp only [he, ↓reduceIte]; push_cast; field_simp [hn0]; ring
    · simp only [he, ↓reduceIte]; push_cast; field_simp [hn0]; ring

/-! ### Section 4: Polymorphic Kernel-Checked Finite Subgroup, Conjugacy-Class, and Bin-Sum Engine -/

private lemma list_pmap_eq_map_total {α β : Type*} {p : α → Prop}
    (f : ∀ a, p a → β) (g : α → β) (L : List α) (h : ∀ a ∈ L, p a)
    (hfg : ∀ a (ha : p a), g a = f a ha) :
    L.pmap f h = L.map g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.pmap, List.map, hfg x (h x List.mem_cons_self)]
    congr 1
    exact ih (fun a ha => h a (List.mem_cons_of_mem x ha))

private def listNodup {α : Type*} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!xs.elem x) && listNodup xs

private lemma listNodup_sound {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, listNodup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodup_sound h.2⟩
    intro hx
    have : xs.elem x = true := List.elem_eq_true_of_mem hx
    rw [h.1] at this; cases this

private lemma mem_of_elem_true {α : Type*} [DecidableEq α] {L : List α} {x : α}
    (h : L.elem x = true) : x ∈ L :=
  List.mem_of_elem_eq_true h

private def bfsTreeOK {α : Type*} [DecidableEq α] (s1 s2 : α → α) :
    List (α × α × Bool) → List α → Bool
  | [], _ => true
  | (x, p, b) :: rest, seen =>
    seen.elem p && ((if b then s2 p else s1 p) == x) && bfsTreeOK s1 s2 rest (x :: seen)

private lemma bfsTreeOK_append {α : Type*} [DecidableEq α] (s1 s2 : α → α)
    (l1 l2 : List (α × α × Bool)) (seen : List α)
    (h1 : bfsTreeOK s1 s2 l1 seen = true)
    (h2 : bfsTreeOK s1 s2 l2 ((l1.map Prod.fst).reverse ++ seen) = true) :
    bfsTreeOK s1 s2 (l1 ++ l2) seen = true := by
  induction l1 generalizing seen with
  | nil => simpa using h2
  | cons t rest ih =>
    rcases t with ⟨x, p, b⟩
    simp only [bfsTreeOK, Bool.and_eq_true] at h1
    simp only [List.cons_append, bfsTreeOK, Bool.and_eq_true]
    refine ⟨h1.1, ih (x :: seen) h1.2 ?_⟩
    simpa [List.append_assoc] using h2

private lemma list_all_split {α : Type*} (L : List α) (n : ℕ) (p : α → Bool)
    (h1 : (L.take n).all p = true) (h2 : (L.drop n).all p = true) : L.all p = true := by
  rw [← List.take_append_drop n L, List.all_append, h1, h2]; rfl

private lemma bfsTreeOK_sound {α : Type*} [DecidableEq α] (s1 s2 : α → α) (P : α → Prop)
    (h1 : ∀ x, P x → P (s1 x)) (h2 : ∀ x, P x → P (s2 x)) :
    ∀ (steps : List (α × α × Bool)) (seen : List α),
      (∀ x ∈ seen, P x) → bfsTreeOK s1 s2 steps seen = true →
      ∀ x ∈ steps.map Prod.fst, P x
  | [], _, _, _, _, h => nomatch h
  | (x, p, b) :: rest, seen, hseen, hok, y, hy => by
    simp only [bfsTreeOK, Bool.and_eq_true, beq_iff_eq] at hok
    have hp : P p := hseen p (mem_of_elem_true hok.1.1)
    have hx : P x := by
      cases b with
      | false =>
        have h12 : s1 p = x := by simpa using hok.1.2
        exact h12 ▸ h1 p hp
      | true =>
        have h12 : s2 p = x := by simpa using hok.1.2
        exact h12 ▸ h2 p hp
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact bfsTreeOK_sound s1 s2 P h1 h2 rest (x :: seen)
        (fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) (hseen z)) hok.2 y hy'

private def classMembers {α : Type*} (c : α × List (α × α × Bool)) : List α :=
  c.1 :: c.2.map Prod.fst

private def certStepOK {α : Type*} [DecidableEq α]
    (L : List α) (one g1 g2 : α) (ok : α → α → Bool) (mul : α → α → α) (starA : α → α) : Bool :=
  let c1 := fun x => mul (mul g1 x) (starA g1)
  let c2 := fun x => mul (mul g2 x) (starA g2)
  L.elem one && L.elem g1 && L.elem g2 &&
  L.all (fun x =>
    ok g1 x && L.elem (mul g1 x) &&
    ok g2 x && L.elem (mul g2 x) &&
    L.elem (starA x) &&
    ok (mul g1 x) (starA g1) && L.elem (c1 x) &&
    ok (mul g2 x) (starA g2) && L.elem (c2 x))

private def certGenOK {α : Type*} [DecidableEq α]
    (L : List α) (one g1 g2 : α) (mul : α → α → α) (genSteps : List (α × α × Bool)) : Bool :=
  bfsTreeOK (mul g1) (mul g2) genSteps [one] &&
  L.all (fun x => (one :: genSteps.map Prod.fst).elem x)

private def certClsOK {α : Type*} [DecidableEq α]
    (L : List α) (g1 g2 : α) (mul : α → α → α) (starA : α → α)
    (classes : List (α × List (α × α × Bool))) : Bool :=
  let c1 := fun x => mul (mul g1 x) (starA g1)
  let c2 := fun x => mul (mul g2 x) (starA g2)
  classes.all (fun c =>
    let ms := classMembers c
    L.elem c.1 && bfsTreeOK c1 c2 c.2 [c.1] &&
    ms.all (fun x => L.elem x && ms.elem (c1 x) && ms.elem (c2 x)))

private def certPartOK {α : Type*} [DecidableEq α]
    (L : List α) (classes : List (α × List (α × α × Bool))) : Bool :=
  L.all (fun x => classes.any (fun c => (classMembers c).elem x)) &&
  listNodup (classes.flatMap classMembers)

private lemma nodup_flatMap_parts {α β γ : Type*} {f : α → List β} :
    ∀ (cs : List α), (cs.flatMap f).Nodup →
      (∀ c ∈ cs, (f c).Nodup) ∧
      (∀ (g : α → γ) (rep : α → β),
        (∀ c ∈ cs, rep c ∈ f c) →
        (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, g c₁ = g c₂ → rep c₁ ∈ f c₂) →
        (cs.map g).Nodup)
  | [], _ => ⟨(fun _ h => nomatch h), fun _ _ _ _ => List.nodup_nil⟩
  | c :: cs, h => by
    simp only [List.flatMap_cons, List.nodup_append] at h
    rcases h with ⟨hfc, hrest, hdisj⟩
    have ih := @nodup_flatMap_parts α β γ f cs hrest
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hfc
      · exact ih.1 x hx'
    · intro g rep hrep heq
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih.2 g rep (fun x hx => hrep x (List.mem_cons_of_mem c hx))
        (fun x1 hx1 x2 hx2 h12 => heq x1 (List.mem_cons_of_mem c hx1) x2 (List.mem_cons_of_mem c hx2) h12)⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨c', hc', hgc⟩
      have hrc : rep c ∈ f c' :=
        heq c List.mem_cons_self c' (List.mem_cons_of_mem c hc') hgc.symm
      have hflat : rep c ∈ cs.flatMap f := List.mem_flatMap.mpr ⟨c', hc', hrc⟩
      exact hdisj (rep c) (hrep c List.mem_cons_self) (rep c) hflat rfl

private lemma conjClassIn_eq_of_conj {H : Subgroup UnitQuat} {S : Finset UnitQuat}
    (hS : ∀ q, q ∈ S ↔ q ∈ H) {x y h : UnitQuat} (hh : h ∈ S) (hxy : y = h * x * h⁻¹) :
    conjClassIn S y = conjClassIn S x := by
  ext z
  simp only [conjClassIn, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k * h, (hS _).mpr (H.mul_mem ((hS _).mp hk) ((hS _).mp hh)), ?_⟩
    rw [hxy]; group
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k * h⁻¹, (hS _).mpr (H.mul_mem ((hS _).mp hk) (H.inv_mem ((hS _).mp hh))), ?_⟩
    rw [hxy]; group

private lemma finGroupCert_sound {α : Type*} [DecidableEq α]
    (L : List α) (one g1 g2 : α) (ok : α → α → Bool) (mul : α → α → α) (starA : α → α)
    (genSteps : List (α × α × Bool)) (classes : List (α × List (α × α × Bool)))
    (toU : α → UnitQuat)
    (hInj : ∀ x ∈ L, ∀ y ∈ L, toU x = toU y → x = y)
    (hOne : toU one = 1)
    (hStar : ∀ x ∈ L, toU (starA x) = (toU x)⁻¹)
    (hMul : ∀ x ∈ L, ∀ y ∈ L, ok x y = true → mul x y ∈ L → toU (mul x y) = toU x * toU y)
    (hNodupB : listNodup L = true)
    (hStepCert : certStepOK L one g1 g2 ok mul starA = true)
    (hGenCert : certGenOK L one g1 g2 mul genSteps = true)
    (hClsB : certClsOK L g1 g2 mul starA classes = true)
    (hPartCert : certPartOK L classes = true) :
    let S : Finset UnitQuat := (L.map toU).toFinset
    (∃ H : Subgroup UnitQuat, ∀ q : UnitQuat, q ∈ S ↔ q ∈ H) ∧
    S.card = L.length ∧
    (conjClassesOf S).card = classes.length ∧
    (conjClassesOf S).val.map Finset.card = Multiset.ofList (classes.map (fun c => (classMembers c).length)) ∧
    (∀ c ∈ classes, conjClassIn S (toU c.1) = ((classMembers c).map toU).toFinset ∧
      (conjClassIn S (toU c.1)).card = (classMembers c).length) := by
  intro S
  unfold certStepOK at hStepCert; simp only [Bool.and_eq_true] at hStepCert
  rcases hStepCert with ⟨⟨⟨hOneB, hG1B⟩, hG2B⟩, hStepB⟩
  unfold certGenOK at hGenCert; simp only [Bool.and_eq_true] at hGenCert
  rcases hGenCert with ⟨hGenB, hGenCovB⟩
  unfold certClsOK at hClsB
  unfold certPartOK at hPartCert; simp only [Bool.and_eq_true] at hPartCert
  rcases hPartCert with ⟨hCovB, hFlatNodupB⟩
  have hNodupL : L.Nodup := listNodup_sound hNodupB
  have hOneMem : one ∈ L := mem_of_elem_true hOneB
  have hG1Mem : g1 ∈ L := mem_of_elem_true hG1B
  have hG2Mem : g2 ∈ L := mem_of_elem_true hG2B
  have hStep : ∀ x ∈ L,
      ok g1 x = true ∧ mul g1 x ∈ L ∧
      ok g2 x = true ∧ mul g2 x ∈ L ∧
      starA x ∈ L ∧
      ok (mul g1 x) (starA g1) = true ∧ mul (mul g1 x) (starA g1) ∈ L ∧
      ok (mul g2 x) (starA g2) = true ∧ mul (mul g2 x) (starA g2) ∈ L := by
    intro x hx
    have h := List.all_eq_true.mp hStepB x hx
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩
    exact ⟨a1, mem_of_elem_true a2, a3, mem_of_elem_true a4, mem_of_elem_true a5,
      a6, mem_of_elem_true a7, a8, mem_of_elem_true a9⟩
  have hS_mem : ∀ q, q ∈ S ↔ ∃ x ∈ L, toU x = q := by
    intro q; simp [S]
  have hOneS : (1 : UnitQuat) ∈ S := (hS_mem 1).mpr ⟨one, hOneMem, hOne⟩
  have hMulG1S : ∀ q ∈ S, toU g1 * q ∈ S := by
    intro q hq
    rcases (hS_mem q).mp hq with ⟨x, hx, rfl⟩
    have hs := hStep x hx
    exact (hS_mem _).mpr ⟨mul g1 x, hs.2.1, hMul g1 hG1Mem x hx hs.1 hs.2.1⟩
  have hMulG2S : ∀ q ∈ S, toU g2 * q ∈ S := by
    intro q hq
    rcases (hS_mem q).mp hq with ⟨x, hx, rfl⟩
    have hs := hStep x hx
    exact (hS_mem _).mpr ⟨mul g2 x, hs.2.2.2.1, hMul g2 hG2Mem x hx hs.2.2.1 hs.2.2.2.1⟩
  have hInvS : ∀ q ∈ S, q⁻¹ ∈ S := by
    intro q hq
    rcases (hS_mem q).mp hq with ⟨x, hx, rfl⟩
    have hs := hStep x hx
    exact (hS_mem _).mpr ⟨starA x, hs.2.2.2.2.1, hStar x hx⟩
  -- 1-step BFS tree induction for subgroup closure (depth 1!)
  have hGenMul : ∀ x ∈ one :: genSteps.map Prod.fst, x ∈ L ∧ ∀ q ∈ S, toU x * q ∈ S := by
    have hbase : ∀ x ∈ [one], x ∈ L ∧ ∀ q ∈ S, toU x * q ∈ S := by
      intro x hx
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨hOneMem, fun q hq => by simpa [hOne] using hq⟩
    have hrest := bfsTreeOK_sound (mul g1) (mul g2) (fun x => x ∈ L ∧ ∀ q ∈ S, toU x * q ∈ S)
      (fun x hx => by
        have hs := hStep x hx.1
        refine ⟨hs.2.1, fun q hq => ?_⟩
        rw [hMul g1 hG1Mem x hx.1 hs.1 hs.2.1, mul_assoc]
        exact hMulG1S _ (hx.2 q hq))
      (fun x hx => by
        have hs := hStep x hx.1
        refine ⟨hs.2.2.2.1, fun q hq => ?_⟩
        rw [hMul g2 hG2Mem x hx.1 hs.2.2.1 hs.2.2.2.1, mul_assoc]
        exact hMulG2S _ (hx.2 q hq))
      genSteps [one] hbase hGenB
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hbase x List.mem_cons_self
    · exact hrest x hx'
  have hMulS : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
    intro p hp q hq
    rcases (hS_mem p).mp hp with ⟨x, hx, rfl⟩
    have hmem : x ∈ one :: genSteps.map Prod.fst := mem_of_elem_true (List.all_eq_true.mp hGenCovB x hx)
    exact (hGenMul x hmem).2 q hq
  let H : Subgroup UnitQuat := {
    carrier := (S : Set UnitQuat)
    one_mem' := hOneS
    mul_mem' := fun hp hq => hMulS _ hp _ hq
    inv_mem' := fun hp => hInvS _ hp
  }
  have hHS : ∀ q, q ∈ S ↔ q ∈ H := fun _ => Iff.rfl
  have hNodupMap : (L.map toU).Nodup := List.Nodup.map_on hInj hNodupL
  have hCardS : S.card = L.length := by
    rw [List.toFinset_card_of_nodup hNodupMap, List.length_map]
  let c1 : α → α := fun x => mul (mul g1 x) (starA g1)
  let c2 : α → α := fun x => mul (mul g2 x) (starA g2)
  have hc1U : ∀ x ∈ L, toU (c1 x) = toU g1 * toU x * (toU g1)⁻¹ := by
    intro x hx
    have hs := hStep x hx
    have hsg1 := hStep g1 hG1Mem
    rw [hMul (mul g1 x) hs.2.1 (starA g1) hsg1.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
      hMul g1 hG1Mem x hx hs.1 hs.2.1, hStar g1 hG1Mem]
  have hc2U : ∀ x ∈ L, toU (c2 x) = toU g2 * toU x * (toU g2)⁻¹ := by
    intro x hx
    have hs := hStep x hx
    have hsg2 := hStep g2 hG2Mem
    rw [hMul (mul g2 x) hs.2.2.2.1 (starA g2) hsg2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2,
      hMul g2 hG2Mem x hx hs.2.2.1 hs.2.2.2.1, hStar g2 hG2Mem]
  have hFlatNodup : (classes.flatMap classMembers).Nodup := listNodup_sound hFlatNodupB
  have hParts := @nodup_flatMap_parts _ _ (Finset UnitQuat) _ classes hFlatNodup
  have hClsEq : ∀ c ∈ classes,
      conjClassIn S (toU c.1) = ((classMembers c).map toU).toFinset ∧
      (conjClassIn S (toU c.1)).card = (classMembers c).length := by
    intro c hc
    have hcb := List.all_eq_true.mp hClsB c hc
    simp only [Bool.and_eq_true] at hcb
    rcases hcb with ⟨⟨hRepL, hTreeB⟩, hClosedB⟩
    have hRepL' : c.1 ∈ L := mem_of_elem_true hRepL
    have hRepM' : c.1 ∈ classMembers c := List.mem_cons_self
    have hClosed : ∀ x ∈ classMembers c, x ∈ L ∧ c1 x ∈ classMembers c ∧ c2 x ∈ classMembers c := by
      intro x hx
      have h := List.all_eq_true.mp hClosedB x hx
      simp only [Bool.and_eq_true] at h
      exact ⟨mem_of_elem_true h.1.1, mem_of_elem_true h.1.2, mem_of_elem_true h.2⟩
    let C : Finset UnitQuat := ((classMembers c).map toU).toFinset
    -- Direction 1: conjClassIn S (toU c.1) ⊆ C via 1-step BFS tree on genSteps
    have hConjClosed : ∀ x ∈ one :: genSteps.map Prod.fst,
        x ∈ L ∧ ∀ y ∈ classMembers c, toU x * toU y * (toU x)⁻¹ ∈ C := by
      have hbase : ∀ x ∈ [one], x ∈ L ∧ ∀ y ∈ classMembers c, toU x * toU y * (toU x)⁻¹ ∈ C := by
        intro x hx
        rw [List.mem_singleton] at hx; subst hx
        refine ⟨hOneMem, fun y hy => ?_⟩
        simp only [C, hOne, one_mul, inv_one, mul_one, List.mem_toFinset, List.mem_map]
        exact ⟨y, hy, rfl⟩
      have hrest := bfsTreeOK_sound (mul g1) (mul g2)
        (fun x => x ∈ L ∧ ∀ y ∈ classMembers c, toU x * toU y * (toU x)⁻¹ ∈ C)
        (fun x hx => by
          have hs := hStep x hx.1
          refine ⟨hs.2.1, fun y hy => ?_⟩
          have hz := hx.2 y hy
          simp only [C, List.mem_toFinset, List.mem_map] at hz ⊢
          rcases hz with ⟨z, hzM, hzEq⟩
          have hzC := hClosed z hzM
          refine ⟨c1 z, hzC.2.1, ?_⟩
          rw [hMul g1 hG1Mem x hx.1 hs.1 hs.2.1, hc1U z hzC.1, hzEq]; group)
        (fun x hx => by
          have hs := hStep x hx.1
          refine ⟨hs.2.2.2.1, fun y hy => ?_⟩
          have hz := hx.2 y hy
          simp only [C, List.mem_toFinset, List.mem_map] at hz ⊢
          rcases hz with ⟨z, hzM, hzEq⟩
          have hzC := hClosed z hzM
          refine ⟨c2 z, hzC.2.2, ?_⟩
          rw [hMul g2 hG2Mem x hx.1 hs.2.2.1 hs.2.2.2.1, hc2U z hzC.1, hzEq]; group)
        genSteps [one] hbase hGenB
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbase x List.mem_cons_self
      · exact hrest x hx'
    -- Direction 2: C ⊆ conjClassIn S (toU c.1) via 1-step BFS tree on c.2
    have hReach : ∀ x ∈ classMembers c, x ∈ L ∧ toU x ∈ conjClassIn S (toU c.1) := by
      have hbase : ∀ x ∈ [c.1], x ∈ L ∧ toU x ∈ conjClassIn S (toU c.1) := by
        intro x hx
        rw [List.mem_singleton] at hx; subst hx
        refine ⟨hRepL', Finset.mem_image.mpr ⟨1, hOneS, by group⟩⟩
      have hrest := bfsTreeOK_sound c1 c2 (fun x => x ∈ L ∧ toU x ∈ conjClassIn S (toU c.1))
        (fun x hx => by
          have hs := hStep x hx.1
          refine ⟨hs.2.2.2.2.2.2.1, ?_⟩
          rw [conjClassIn, Finset.mem_image] at hx ⊢
          rcases hx.2 with ⟨h, hh, hEq⟩
          refine ⟨toU g1 * h, hMulG1S h hh, ?_⟩
          rw [hc1U x hx.1, ← hEq]; group)
        (fun x hx => by
          have hs := hStep x hx.1
          refine ⟨hs.2.2.2.2.2.2.2.2, ?_⟩
          rw [conjClassIn, Finset.mem_image] at hx ⊢
          rcases hx.2 with ⟨h, hh, hEq⟩
          refine ⟨toU g2 * h, hMulG2S h hh, ?_⟩
          rw [hc2U x hx.1, ← hEq]; group)
        c.2 [c.1] hbase hTreeB
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbase c.1 List.mem_cons_self
      · exact hrest x hx'
    have hFinEq : conjClassIn S (toU c.1) = C := by
      ext q
      constructor
      · intro hq
        rw [conjClassIn, Finset.mem_image] at hq
        rcases hq with ⟨h, hh, rfl⟩
        rcases (hS_mem h).mp hh with ⟨xh, hxh, rfl⟩
        have hmem : xh ∈ one :: genSteps.map Prod.fst := mem_of_elem_true (List.all_eq_true.mp hGenCovB xh hxh)
        exact (hConjClosed xh hmem).2 c.1 hRepM'
      · intro hq
        simp only [C, List.mem_toFinset, List.mem_map] at hq
        rcases hq with ⟨x, hxM, rfl⟩
        exact (hReach x hxM).2
    refine ⟨hFinEq, ?_⟩
    rw [hFinEq]
    have hSubInj : ∀ x ∈ classMembers c, ∀ y ∈ classMembers c, toU x = toU y → x = y :=
      fun x hx y hy hxy => hInj x (hClosed x hx).1 y (hClosed y hy).1 hxy
    have hMapNodup : ((classMembers c).map toU).Nodup := List.Nodup.map_on hSubInj (hParts.1 c hc)
    rw [List.toFinset_card_of_nodup hMapNodup, List.length_map]
  let clsFin : α × List (α × α × Bool) → Finset UnitQuat := fun c => ((classMembers c).map toU).toFinset
  have hClsFinEq : conjClassesOf S = (classes.map clsFin).toFinset := by
    ext C
    simp only [conjClassesOf, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases (hS_mem q).mp hq with ⟨x, hx, rfl⟩
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hCovB x hx)
      rcases hany with ⟨c, hc, hxM⟩
      have hxM' : x ∈ classMembers c := mem_of_elem_true hxM
      have hmemC : toU x ∈ conjClassIn S (toU c.1) := by
        rw [(hClsEq c hc).1, List.mem_toFinset, List.mem_map]
        exact ⟨x, hxM', rfl⟩
      rw [conjClassIn, Finset.mem_image] at hmemC
      rcases hmemC with ⟨h, hh, hEq⟩
      refine ⟨c, hc, ?_⟩
      change ((classMembers c).map toU).toFinset = conjClassIn S (toU x)
      rw [← (hClsEq c hc).1]
      exact (conjClassIn_eq_of_conj hHS hh hEq.symm).symm
    · rintro ⟨c, hc, rfl⟩
      have hcb := List.all_eq_true.mp hClsB c hc
      simp only [Bool.and_eq_true] at hcb
      have hRepL' : c.1 ∈ L := mem_of_elem_true hcb.1.1
      exact ⟨toU c.1, (hS_mem _).mpr ⟨c.1, hRepL', rfl⟩, (hClsEq c hc).1⟩
  have hClsNodup : (classes.map clsFin).Nodup := by
    refine hParts.2 clsFin Prod.fst (fun c _ => List.mem_cons_self) ?_
    intro c1 hc1 c2 hc2 h12
    have hcb1 := List.all_eq_true.mp hClsB c1 hc1
    have hcb2 := List.all_eq_true.mp hClsB c2 hc2
    simp only [Bool.and_eq_true] at hcb1 hcb2
    have hmem1 : toU c1.1 ∈ clsFin c1 := by
      simp only [clsFin, List.mem_toFinset, List.mem_map]
      exact ⟨c1.1, List.mem_cons_self, rfl⟩
    rw [h12] at hmem1
    simp only [clsFin, List.mem_toFinset, List.mem_map] at hmem1
    rcases hmem1 with ⟨y, hyM2, hyEq⟩
    have hyL : y ∈ L := by
      have h := List.all_eq_true.mp hcb2.2 y hyM2
      simp only [Bool.and_eq_true] at h
      exact mem_of_elem_true h.1.1
    have hEq : y = c1.1 := hInj y hyL c1.1 (mem_of_elem_true hcb1.1.1) hyEq
    rwa [← hEq]
  have hClsCard : (conjClassesOf S).card = classes.length := by
    rw [hClsFinEq, List.toFinset_card_of_nodup hClsNodup, List.length_map]
  have hClsSizes : (conjClassesOf S).val.map Finset.card = Multiset.ofList (classes.map (fun c => (classMembers c).length)) := by
    rw [hClsFinEq]
    have hval : (classes.map clsFin).toFinset.val = Multiset.ofList (classes.map clsFin) := by
      rw [List.toFinset_val, List.dedup_eq_self.mpr hClsNodup]
    rw [hval, Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    change ((classMembers c).map toU).toFinset.card = (classMembers c).length
    rw [← (hClsEq c hc).1]
    exact (hClsEq c hc).2
  exact ⟨⟨H, hHS⟩, hCardS, hClsCard, hClsSizes, hClsEq⟩

/-! #### Polymorphic Kernel-Checked Half-Trace Bin-Summation Lemma -/

private lemma list_sum_partition {α : Type*} (L : List α) (p : α → Bool) (f : α → ℝ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih] <;> ring

private lemma list_sum_map_const {α : Type*} (L : List α) (v : ℝ) (f : α → ℝ)
    (hf : ∀ x ∈ L, f x = v) : (L.map f).sum = (L.length : ℝ) * v := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    ring

private lemma list_sum_by_keys {α κ : Type*} [DecidableEq κ]
    (getKey : α → κ) (f : κ → ℝ) :
    ∀ (K : List κ) (L : List α), K.Nodup → (∀ x ∈ L, getKey x ∈ K) →
      (L.map (fun x => f (getKey x))).sum =
        (K.map (fun k => ((L.filter (fun x => getKey x == k)).length : ℝ) * f k)).sum
  | [], L, _, hcov => by
    cases L with
    | nil => simp
    | cons x _ => exact nomatch hcov x List.mem_cons_self
  | k :: ks, L, hnod, hcov => by
    rcases List.nodup_cons.mp hnod with ⟨hknot, hksnod⟩
    rw [list_sum_partition L (fun x => getKey x == k)]
    have h1 : ((L.filter (fun x => getKey x == k)).map (fun x => f (getKey x))).sum =
        ((L.filter (fun x => getKey x == k)).length : ℝ) * f k := by
      apply list_sum_map_const
      intro x hx
      rw [List.mem_filter] at hx
      rw [beq_iff_eq.mp hx.2]
    have hcov' : ∀ x ∈ L.filter (fun x => !(getKey x == k)), getKey x ∈ ks := by
      intro x hx
      rw [List.mem_filter, Bool.not_eq_true'] at hx
      rcases List.mem_cons.mp (hcov x hx.1) with heq | hmem
      · rw [heq, beq_self_eq_true] at hx; cases hx.2
      · exact hmem
    have h2 := list_sum_by_keys getKey f ks (L.filter (fun x => !(getKey x == k))) hksnod hcov'
    have hfilter_eq : ∀ k' ∈ ks,
        ((L.filter (fun x => !(getKey x == k))).filter (fun x => getKey x == k')).length =
        (L.filter (fun x => getKey x == k')).length := by
      intro k' hk'
      have hne : k' ≠ k := fun h => hknot (h ▸ hk')
      congr 1
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hx : getKey x = k'
      · simp [hx, hne]
      · simp [beq_false_of_ne hx]
    rw [h1, h2]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    congr 1
    exact List.map_congr_left fun k' hk' => by rw [hfilter_eq k' hk']

private def binsOK {α κ : Type*} [DecidableEq κ] (L : List α) (getKey : α → κ)
    (bins : List (κ × ℕ)) : Bool :=
  listNodup (bins.map Prod.fst) &&
  L.all (fun x => (bins.map Prod.fst).elem (getKey x)) &&
  bins.all (fun p => (L.filter (fun x => getKey x == p.1)).length == p.2)

private lemma finset_sum_by_bins {α κ : Type*} [DecidableEq κ]
    (L : List α) (toU : α → UnitQuat) (getKey : α → κ) (toReal : κ → ℝ)
    (bins : List (κ × ℕ)) (r : ℕ)
    (hNodup : L.Nodup)
    (hInj : ∀ x ∈ L, ∀ y ∈ L, toU x = toU y → x = y)
    (hRe : ∀ x ∈ L, (toU x).val.re = toReal (getKey x))
    (hBins : binsOK L getKey bins = true) :
    ∑ q ∈ (L.map toU).toFinset, chebU q.val.re r =
      (bins.map (fun p => (p.2 : ℝ) * chebU (toReal p.1) r)).sum := by
  unfold binsOK at hBins
  simp only [Bool.and_eq_true] at hBins
  rcases hBins with ⟨⟨hKNod, hCov⟩, hCnt⟩
  have hMapNodup : (L.map toU).Nodup := List.Nodup.map_on hInj hNodup
  rw [List.sum_toFinset _ hMapNodup, List.map_map]
  have hmap : L.map (fun x => chebU (toU x).val.re r) = L.map (fun x => chebU (toReal (getKey x)) r) :=
    List.map_congr_left fun x hx => by rw [hRe x hx]
  change (L.map (fun x => chebU (toU x).val.re r)).sum = _
  rw [hmap, list_sum_by_keys getKey (fun k => chebU (toReal k) r) (bins.map Prod.fst) L
    (listNodup_sound hKNod) (fun x hx => mem_of_elem_true (List.all_eq_true.mp hCov x hx)), List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hlen : (L.filter (fun x => getKey x == p.1)).length = p.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp hCnt p hp)
  simp only [Function.comp_apply, hlen]

/-! ### Section 5: Exact Algebraic Integer Bridges & Certificates for `2T*`, `2O*`, `2I*` (Theorems 5–8) -/

/-! #### 5A: `HQ2` (`2T*`, 24 elements, 7 classes, 5 half-trace bins) -/

private lemma t24List_norm4 : ∀ x ∈ t24List, x.norm4 = 4 := by
  intro x hx
  exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : t24List.all (fun y => y.norm4 == 4) = true) x hx)

private lemma o48List_norm4 : ∀ x ∈ o48List, x.norm4 = ⟨4, 0⟩ := by
  intro x hx
  exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : o48List.all (fun y => y.norm4 == ⟨4, 0⟩) = true) x hx)

private lemma i120List_norm16 : ∀ x ∈ i120List, x.norm16 = ⟨16, 0⟩ := by
  intro x hx
  exact beq_iff_eq.mp (List.all_eq_true.mp (rfl : i120List.all (fun y => y.norm16 == ⟨16, 0⟩) = true) x hx)

private def HQ2.mulRaw (x y : HQ2) : HQ2 :=
  ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
   x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
   x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
   x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩

private def HQ2.mulOK (x y : HQ2) : Bool :=
  let r := HQ2.mulRaw x y
  (r.a % 2 == 0) && (r.b % 2 == 0) && (r.c % 2 == 0) && (r.d % 2 == 0)

private def HQ2.mul (x y : HQ2) : HQ2 :=
  let r := HQ2.mulRaw x y
  ⟨r.a / 2, r.b / 2, r.c / 2, r.d / 2⟩

private def HQ2.starA (x : HQ2) : HQ2 := ⟨x.a, -x.b, -x.c, -x.d⟩

private noncomputable def hq2ToU (x : HQ2) : UnitQuat :=
  if h : x.norm4 = 4 then x.toUnitQuat h else 1

private lemma int_div2_cast_real {n : ℤ} (h : n % 2 = 0) : ((n / 2 : ℤ) : ℝ) = (n : ℝ) / 2 := by
  have hd : 2 * (n / 2) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
  have hdR : (2 : ℝ) * ((n / 2 : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast hd
  linarith

private lemma hq2ToU_inj : ∀ x ∈ t24List, ∀ y ∈ t24List, hq2ToU x = hq2ToU y → x = y := by
  intro x hx y hy hxy
  have hnx := t24List_norm4 x hx
  have hny := t24List_norm4 y hy
  simp only [hq2ToU, dif_pos hnx, dif_pos hny] at hxy
  have hq : x.toQuat = y.toQuat := congrArg Subtype.val hxy
  have ha : x.a = y.a := by
    have := congrArg QuaternionAlgebra.re hq
    simp only [HQ2.toQuat] at this
    exact_mod_cast (show (x.a : ℝ) = (y.a : ℝ) by linarith)
  have hb : x.b = y.b := by
    have := congrArg QuaternionAlgebra.imI hq
    simp only [HQ2.toQuat] at this
    exact_mod_cast (show (x.b : ℝ) = (y.b : ℝ) by linarith)
  have hc : x.c = y.c := by
    have := congrArg QuaternionAlgebra.imJ hq
    simp only [HQ2.toQuat] at this
    exact_mod_cast (show (x.c : ℝ) = (y.c : ℝ) by linarith)
  have hd : x.d = y.d := by
    have := congrArg QuaternionAlgebra.imK hq
    simp only [HQ2.toQuat] at this
    exact_mod_cast (show (x.d : ℝ) = (y.d : ℝ) by linarith)
  cases x; cases y; congr

private lemma hq2ToU_one : hq2ToU ⟨2, 0, 0, 0⟩ = 1 := by
  have hn : (⟨2, 0, 0, 0⟩ : HQ2).norm4 = 4 := rfl
  simp only [hq2ToU, dif_pos hn]
  apply Subtype.ext
  ext <;> simp [HQ2.toUnitQuat, HQ2.toQuat]

private lemma hq2ToU_star : ∀ x ∈ t24List, hq2ToU (HQ2.starA x) = (hq2ToU x)⁻¹ := by
  intro x hx
  have hnx := t24List_norm4 x hx
  have hns : (HQ2.starA x).norm4 = 4 := by
    unfold HQ2.norm4 HQ2.starA at *; linarith
  simp only [hq2ToU, dif_pos hnx, dif_pos hns]
  apply Subtype.ext
  ext <;> simp [HQ2.toUnitQuat, HQ2.toQuat, HQ2.starA] <;> ring

private lemma hq2ToU_mul : ∀ x ∈ t24List, ∀ y ∈ t24List,
    HQ2.mulOK x y = true → HQ2.mul x y ∈ t24List → hq2ToU (HQ2.mul x y) = hq2ToU x * hq2ToU y := by
  intro x hx y hy hok hmem
  have hnx := t24List_norm4 x hx
  have hny := t24List_norm4 y hy
  have hnxy := t24List_norm4 _ hmem
  simp only [hq2ToU, dif_pos hnx, dif_pos hny, dif_pos hnxy]
  unfold HQ2.mulOK at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  apply Subtype.ext
  ext
  · change (((HQ2.mulRaw x y).a / 2 : ℤ) : ℝ) / 2 = _
    rw [int_div2_cast_real ha]; simp [HQ2.toUnitQuat, HQ2.toQuat, HQ2.mulRaw]; ring
  · change (((HQ2.mulRaw x y).b / 2 : ℤ) : ℝ) / 2 = _
    rw [int_div2_cast_real hb]; simp [HQ2.toUnitQuat, HQ2.toQuat, HQ2.mulRaw]; ring
  · change (((HQ2.mulRaw x y).c / 2 : ℤ) : ℝ) / 2 = _
    rw [int_div2_cast_real hc]; simp [HQ2.toUnitQuat, HQ2.toQuat, HQ2.mulRaw]; ring
  · change (((HQ2.mulRaw x y).d / 2 : ℤ) : ℝ) / 2 = _
    rw [int_div2_cast_real hd]; simp [HQ2.toUnitQuat, HQ2.toQuat, HQ2.mulRaw]; ring

private lemma binaryTetrahedralElems_eq_map :
    binaryTetrahedralElems = (t24List.map hq2ToU).toFinset := by
  rw [binaryTetrahedralElems, list_pmap_eq_map_total HQ2.toUnitQuat hq2ToU t24List t24List_norm4
    (fun a ha => by simp [hq2ToU, dif_pos ha])]

private def t24GenSteps : List (ℕ × ℕ × Bool) :=
  [(23,0,false), (22,0,true), (16,23,false), (2,23,true), (4,22,false), (17,22,true), (13,16,true),
   (14,2,false), (12,2,true), (11,4,false), (15,4,true), (10,17,false), (19,13,false), (5,13,true),
   (21,14,false), (1,14,true), (7,12,false), (6,11,true), (18,15,true), (3,10,false), (20,10,true),
   (8,19,true), (9,1,true)]

private def t24ClassTrees : List (ℕ × List (ℕ × ℕ × Bool)) := [
  (0, []),
  (1, []),
  (2, [(4,2,false), (7,2,true), (6,4,false), (3,7,false), (5,6,true)]),
  (8, [(11,8,true), (13,11,false), (14,13,false)]),
  (9, [(12,9,false), (10,12,false), (15,10,true)]),
  (16, [(19,16,true), (21,19,false), (22,21,false)]),
  (17, [(20,17,false), (18,20,false), (23,18,true)]),
]

private def t24Gen : List (HQ2 × HQ2 × Bool) :=
  t24GenSteps.map (fun t => (t24List.getD t.1 ⟨2,0,0,0⟩, t24List.getD t.2.1 ⟨2,0,0,0⟩, t.2.2))

private def t24Classes : List (HQ2 × List (HQ2 × HQ2 × Bool)) :=
  t24ClassTrees.map (fun p =>
    (t24List.getD p.1 ⟨2,0,0,0⟩,
     p.2.map (fun q => (t24List.getD q.1 ⟨2,0,0,0⟩, t24List.getD q.2.1 ⟨2,0,0,0⟩, q.2.2))))

private lemma t24_nodup_ok : listNodup t24List = true := rfl
private lemma t24_step_ok :
    certStepOK t24List ⟨2,0,0,0⟩ ⟨-1,-1,-1,-1⟩ ⟨-1,-1,-1,1⟩ HQ2.mulOK HQ2.mul HQ2.starA = true := rfl
private lemma t24_gen_ok :
    certGenOK t24List ⟨2,0,0,0⟩ ⟨-1,-1,-1,-1⟩ ⟨-1,-1,-1,1⟩ HQ2.mul t24Gen = true := rfl
private lemma t24_cls_ok :
    certClsOK t24List ⟨-1,-1,-1,-1⟩ ⟨-1,-1,-1,1⟩ HQ2.mul HQ2.starA t24Classes = true := rfl
private lemma t24_part_ok : certPartOK t24List t24Classes = true := rfl

private def t24Bins : List (ℤ × ℕ) := [(2, 1), (-2, 1), (0, 6), (1, 8), (-1, 8)]

private lemma t24_bins_ok : binsOK t24List HQ2.a t24Bins = true := rfl

/-! #### 5B: `HQSqrt2` (`2O*`, 48 elements, 8 classes, 7 half-trace bins) -/

private def Z2.sub (x y : Z2) : Z2 := ⟨x.r0 - y.r0, x.r1 - y.r1⟩
private def Z2.neg (x : Z2) : Z2 := ⟨-x.r0, -x.r1⟩
private def Z2.div2OK (x : Z2) : Bool := (x.r0 % 2 == 0) && (x.r1 % 2 == 0)
private def Z2.div2 (x : Z2) : Z2 := ⟨x.r0 / 2, x.r1 / 2⟩

private lemma z2_toReal_injective : Function.Injective Z2.toReal := by
  intro x y h
  have h1 : (x.r0 : ℝ) + (x.r1 : ℝ) * Real.sqrt 2 = (y.r0 : ℝ) + (y.r1 : ℝ) * Real.sqrt 2 := by
    unfold Z2.toReal at h; linarith
  by_cases h1eq : x.r1 = y.r1
  · have h0R : (x.r0 : ℝ) = (y.r0 : ℝ) := by rw [h1eq] at h1; linarith
    have h0 : x.r0 = y.r0 := by exact_mod_cast h0R
    cases x; cases y; congr
  · exfalso
    have hne : ((x.r1 : ℝ) - (y.r1 : ℝ)) ≠ 0 := by
      intro hz; exact h1eq (by exact_mod_cast sub_eq_zero.mp hz)
    let q : ℚ := ((y.r0 - x.r0 : ℤ) : ℚ) / ((x.r1 - y.r1 : ℤ) : ℚ)
    have hq : (q : ℝ) = Real.sqrt 2 := by
      dsimp only [q]; push_cast; rw [div_eq_iff hne]; linarith
    exact irrational_sqrt_two ⟨q, hq⟩

private lemma z2_toReal_add (x y : Z2) : (Z2.add x y).toReal = x.toReal + y.toReal := by
  simp [Z2.add, Z2.toReal]; ring

private lemma z2_toReal_sub (x y : Z2) : (Z2.sub x y).toReal = x.toReal - y.toReal := by
  simp [Z2.sub, Z2.toReal]; ring

private lemma z2_toReal_neg (x : Z2) : (Z2.neg x).toReal = -x.toReal := by
  simp [Z2.neg, Z2.toReal]; ring

private lemma z2_toReal_mul_half (x y : Z2) : (Z2.mul x y).toReal / 2 = x.toReal * y.toReal := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Z2.mul, Z2.toReal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  rw [h2]; ring

private lemma z2_toReal_div2 {x : Z2} (h : Z2.div2OK x = true) : (Z2.div2 x).toReal = x.toReal / 2 := by
  unfold Z2.div2OK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [Z2.div2, Z2.toReal, int_div2_cast_real h.1, int_div2_cast_real h.2]
  ring

private def HQSqrt2.mulRaw (x y : HQSqrt2) : HQSqrt2 :=
  ⟨Z2.sub (Z2.sub (Z2.sub (Z2.mul x.a y.a) (Z2.mul x.b y.b)) (Z2.mul x.c y.c)) (Z2.mul x.d y.d),
   Z2.sub (Z2.add (Z2.add (Z2.mul x.a y.b) (Z2.mul x.b y.a)) (Z2.mul x.c y.d)) (Z2.mul x.d y.c),
   Z2.add (Z2.add (Z2.sub (Z2.mul x.a y.c) (Z2.mul x.b y.d)) (Z2.mul x.c y.a)) (Z2.mul x.d y.b),
   Z2.add (Z2.sub (Z2.add (Z2.mul x.a y.d) (Z2.mul x.b y.c)) (Z2.mul x.c y.b)) (Z2.mul x.d y.a)⟩

private def HQSqrt2.mulOK (x y : HQSqrt2) : Bool :=
  let r := HQSqrt2.mulRaw x y
  Z2.div2OK r.a && Z2.div2OK r.b && Z2.div2OK r.c && Z2.div2OK r.d

private def HQSqrt2.mul (x y : HQSqrt2) : HQSqrt2 :=
  let r := HQSqrt2.mulRaw x y
  ⟨Z2.div2 r.a, Z2.div2 r.b, Z2.div2 r.c, Z2.div2 r.d⟩

private def HQSqrt2.starA (x : HQSqrt2) : HQSqrt2 :=
  ⟨x.a, Z2.neg x.b, Z2.neg x.c, Z2.neg x.d⟩

private noncomputable def hq2sToU (x : HQSqrt2) : UnitQuat :=
  if h : x.norm4 = ⟨4, 0⟩ then x.toUnitQuat h else 1

private lemma hq2sToU_inj : ∀ x ∈ o48List, ∀ y ∈ o48List, hq2sToU x = hq2sToU y → x = y := by
  intro x hx y hy hxy
  have hnx := o48List_norm4 x hx
  have hny := o48List_norm4 y hy
  simp only [hq2sToU, dif_pos hnx, dif_pos hny] at hxy
  have hq : x.toQuat = y.toQuat := congrArg Subtype.val hxy
  have ha := z2_toReal_injective (congrArg QuaternionAlgebra.re hq)
  have hb := z2_toReal_injective (congrArg QuaternionAlgebra.imI hq)
  have hc := z2_toReal_injective (congrArg QuaternionAlgebra.imJ hq)
  have hd := z2_toReal_injective (congrArg QuaternionAlgebra.imK hq)
  cases x; cases y; congr

private lemma hq2sToU_one : hq2sToU ⟨⟨2,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩ = 1 := by
  have hn : (⟨⟨2,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩ : HQSqrt2).norm4 = ⟨4, 0⟩ := rfl
  simp only [hq2sToU, dif_pos hn]
  apply Subtype.ext
  ext <;> simp [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, Z2.toReal]

private lemma hq2sToU_star : ∀ x ∈ o48List, hq2sToU (HQSqrt2.starA x) = (hq2sToU x)⁻¹ := by
  intro x hx
  have hnx := o48List_norm4 x hx
  have hns : (HQSqrt2.starA x).norm4 = ⟨4, 0⟩ := by
    have hneg_sq : ∀ z : Z2, Z2.mul (Z2.neg z) (Z2.neg z) = Z2.mul z z := by
      intro z; simp [Z2.mul, Z2.neg]
    simpa [HQSqrt2.norm4, HQSqrt2.starA, hneg_sq] using hnx
  simp only [hq2sToU, dif_pos hnx, dif_pos hns]
  apply Subtype.ext
  ext <;> simp [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, HQSqrt2.starA, z2_toReal_neg]

private lemma hq2sToU_mul : ∀ x ∈ o48List, ∀ y ∈ o48List,
    HQSqrt2.mulOK x y = true → HQSqrt2.mul x y ∈ o48List →
    hq2sToU (HQSqrt2.mul x y) = hq2sToU x * hq2sToU y := by
  intro x hx y hy hok hmem
  have hnx := o48List_norm4 x hx
  have hny := o48List_norm4 y hy
  have hnxy := o48List_norm4 _ hmem
  simp only [hq2sToU, dif_pos hnx, dif_pos hny, dif_pos hnxy]
  unfold HQSqrt2.mulOK at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  apply Subtype.ext
  ext
  · rw [uq_mul_re]; simp only [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, HQSqrt2.mul]
    rw [z2_toReal_div2 ha]; simp only [HQSqrt2.mulRaw, z2_toReal_sub, sub_div, z2_toReal_mul_half]
  · rw [uq_mul_imI]; simp only [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, HQSqrt2.mul]
    rw [z2_toReal_div2 hb]; simp only [HQSqrt2.mulRaw, z2_toReal_sub, z2_toReal_add, sub_div, add_div, z2_toReal_mul_half]
  · rw [uq_mul_imJ]; simp only [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, HQSqrt2.mul]
    rw [z2_toReal_div2 hc]; simp only [HQSqrt2.mulRaw, z2_toReal_sub, z2_toReal_add, sub_div, add_div, z2_toReal_mul_half]
  · rw [uq_mul_imK]; simp only [HQSqrt2.toUnitQuat, HQSqrt2.toQuat, HQSqrt2.mul]
    rw [z2_toReal_div2 hd]; simp only [HQSqrt2.mulRaw, z2_toReal_sub, z2_toReal_add, sub_div, add_div, z2_toReal_mul_half]

private lemma binaryOctahedralElems_eq_map :
    binaryOctahedralElems = (o48List.map hq2sToU).toFinset := by
  rw [binaryOctahedralElems, list_pmap_eq_map_total HQSqrt2.toUnitQuat hq2sToU o48List o48List_norm4
    (fun a ha => by simp [hq2sToU, dif_pos ha])]

private def o48GenSteps : List (ℕ × ℕ × Bool) :=
  [(23,0,false), (42,0,true), (16,23,false), (28,23,true), (27,42,false), (2,42,true), (32,16,true),
   (30,28,false), (13,28,true), (31,27,false), (15,27,true), (14,2,false), (43,32,false), (22,32,true),
   (44,30,false), (1,30,true), (19,13,false), (20,31,true), (38,15,true), (21,14,false), (37,14,true),
   (29,43,false), (8,43,true), (4,22,false), (10,44,true), (24,1,true), (6,19,false), (26,19,true),
   (9,20,false), (34,20,true), (25,38,false), (33,21,true), (11,37,true), (7,29,true), (46,8,true),
   (47,4,true), (3,10,false), (39,10,true), (45,24,false), (35,6,true), (5,9,false), (41,34,false),
   (40,33,false), (12,33,true), (18,7,false), (36,46,false), (17,3,false)]

private def o48ClassTrees : List (ℕ × List (ℕ × ℕ × Bool)) := [
  (0, []),
  (1, []),
  (2, [(4,2,false), (6,4,false), (5,6,true), (7,5,false), (3,7,false)]),
  (8, [(10,8,true), (9,10,false), (11,10,true), (12,9,false), (13,11,false), (14,12,true), (15,14,true)]),
  (16, [(18,16,true), (17,18,false), (19,18,true), (20,17,false), (21,19,false), (22,20,true), (23,22,true)]),
  (24, [(25,24,false), (26,25,false), (31,26,true), (32,31,false), (30,32,false)]),
  (27, [(29,27,false), (28,27,true), (41,29,true), (33,28,true), (34,41,false), (47,41,true), (35,33,false),
        (39,34,false), (46,47,false), (40,35,false), (45,46,false)]),
  (36, [(37,36,false), (38,37,false), (43,38,true), (44,43,false), (42,44,false)]),
]

private def o48Gen : List (HQSqrt2 × HQSqrt2 × Bool) :=
  o48GenSteps.map (fun t =>
    (o48List.getD t.1 ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, o48List.getD t.2.1 ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, t.2.2))

private def o48Classes : List (HQSqrt2 × List (HQSqrt2 × HQSqrt2 × Bool)) :=
  o48ClassTrees.map (fun p =>
    (o48List.getD p.1 ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,
     p.2.map (fun q =>
       (o48List.getD q.1 ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, o48List.getD q.2.1 ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, q.2.2))))

private lemma o48_nodup_ok : listNodup o48List = true := rfl
private lemma o48_step_ok :
    certStepOK o48List ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩⟩
      ⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩ HQSqrt2.mulOK HQSqrt2.mul HQSqrt2.starA = true := rfl
private lemma o48_gen_ok :
    certGenOK o48List ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩⟩
      ⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩ HQSqrt2.mul o48Gen = true := rfl
private lemma o48_cls_ok :
    certClsOK o48List ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩⟩
      ⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩ HQSqrt2.mul HQSqrt2.starA o48Classes = true := rfl
private lemma o48_part_ok : certPartOK o48List o48Classes = true := rfl

private def o48Bins : List (Z2 × ℕ) :=
  [(⟨2,0⟩, 1), (⟨-2,0⟩, 1), (⟨0,0⟩, 18), (⟨1,0⟩, 8), (⟨-1,0⟩, 8), (⟨0,1⟩, 6), (⟨0,-1⟩, 6)]

private lemma o48_bins_ok : binsOK o48List HQSqrt2.a o48Bins = true := rfl

/-! #### 5C: `HQGold` (`2I*`, 120 elements, 9 classes, 9 half-trace bins) -/

private def Z5.sub (x y : Z5) : Z5 := ⟨x.r0 - y.r0, x.r1 - y.r1⟩
private def Z5.neg (x : Z5) : Z5 := ⟨-x.r0, -x.r1⟩
private def Z5.div4OK (x : Z5) : Bool := (x.r0 % 4 == 0) && (x.r1 % 4 == 0)
private def Z5.div4 (x : Z5) : Z5 := ⟨x.r0 / 4, x.r1 / 4⟩

private lemma int_div4_cast_real {n : ℤ} (h : n % 4 = 0) : ((n / 4 : ℤ) : ℝ) = (n : ℝ) / 4 := by
  have hd : 4 * (n / 4) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
  have hdR : (4 : ℝ) * ((n / 4 : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast hd
  linarith

private lemma z5_toReal_injective : Function.Injective Z5.toReal := by
  intro x y h
  have h1 : (x.r0 : ℝ) + (x.r1 : ℝ) * Real.sqrt 5 = (y.r0 : ℝ) + (y.r1 : ℝ) * Real.sqrt 5 := by
    unfold Z5.toReal at h; linarith
  by_cases h1eq : x.r1 = y.r1
  · have h0R : (x.r0 : ℝ) = (y.r0 : ℝ) := by rw [h1eq] at h1; linarith
    have h0 : x.r0 = y.r0 := by exact_mod_cast h0R
    cases x; cases y; congr
  · exfalso
    have hne : ((x.r1 : ℝ) - (y.r1 : ℝ)) ≠ 0 := by
      intro hz; exact h1eq (by exact_mod_cast sub_eq_zero.mp hz)
    let q : ℚ := ((y.r0 - x.r0 : ℤ) : ℚ) / ((x.r1 - y.r1 : ℤ) : ℚ)
    have hq : (q : ℝ) = Real.sqrt 5 := by
      dsimp only [q]; push_cast; rw [div_eq_iff hne]; linarith
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    exact hirr ⟨q, hq⟩

private lemma z5_toReal_add (x y : Z5) : (Z5.add x y).toReal = x.toReal + y.toReal := by
  simp [Z5.add, Z5.toReal]; ring

private lemma z5_toReal_sub (x y : Z5) : (Z5.sub x y).toReal = x.toReal - y.toReal := by
  simp [Z5.sub, Z5.toReal]; ring

private lemma z5_toReal_neg (x : Z5) : (Z5.neg x).toReal = -x.toReal := by
  simp [Z5.neg, Z5.toReal]; ring

private lemma z5_toReal_mul_quarter (x y : Z5) : (Z5.mul x y).toReal / 4 = x.toReal * y.toReal := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [Z5.mul, Z5.toReal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  rw [h5]; ring

private lemma z5_toReal_div4 {x : Z5} (h : Z5.div4OK x = true) : (Z5.div4 x).toReal = x.toReal / 4 := by
  unfold Z5.div4OK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [Z5.div4, Z5.toReal, int_div4_cast_real h.1, int_div4_cast_real h.2]
  ring

private def HQGold.mulRaw (x y : HQGold) : HQGold :=
  ⟨Z5.sub (Z5.sub (Z5.sub (Z5.mul x.a y.a) (Z5.mul x.b y.b)) (Z5.mul x.c y.c)) (Z5.mul x.d y.d),
   Z5.sub (Z5.add (Z5.add (Z5.mul x.a y.b) (Z5.mul x.b y.a)) (Z5.mul x.c y.d)) (Z5.mul x.d y.c),
   Z5.add (Z5.add (Z5.sub (Z5.mul x.a y.c) (Z5.mul x.b y.d)) (Z5.mul x.c y.a)) (Z5.mul x.d y.b),
   Z5.add (Z5.sub (Z5.add (Z5.mul x.a y.d) (Z5.mul x.b y.c)) (Z5.mul x.c y.b)) (Z5.mul x.d y.a)⟩

private def HQGold.mulOK (x y : HQGold) : Bool :=
  let r := HQGold.mulRaw x y
  Z5.div4OK r.a && Z5.div4OK r.b && Z5.div4OK r.c && Z5.div4OK r.d

private def HQGold.mul (x y : HQGold) : HQGold :=
  let r := HQGold.mulRaw x y
  ⟨Z5.div4 r.a, Z5.div4 r.b, Z5.div4 r.c, Z5.div4 r.d⟩

private def HQGold.starA (x : HQGold) : HQGold :=
  ⟨x.a, Z5.neg x.b, Z5.neg x.c, Z5.neg x.d⟩

private noncomputable def hqgToU (x : HQGold) : UnitQuat :=
  if h : x.norm16 = ⟨16, 0⟩ then x.toUnitQuat h else 1

private lemma hqgToU_inj : ∀ x ∈ i120List, ∀ y ∈ i120List, hqgToU x = hqgToU y → x = y := by
  intro x hx y hy hxy
  have hnx := i120List_norm16 x hx
  have hny := i120List_norm16 y hy
  simp only [hqgToU, dif_pos hnx, dif_pos hny] at hxy
  have hq : x.toQuat = y.toQuat := congrArg Subtype.val hxy
  have ha := z5_toReal_injective (congrArg QuaternionAlgebra.re hq)
  have hb := z5_toReal_injective (congrArg QuaternionAlgebra.imI hq)
  have hc := z5_toReal_injective (congrArg QuaternionAlgebra.imJ hq)
  have hd := z5_toReal_injective (congrArg QuaternionAlgebra.imK hq)
  cases x; cases y; congr

private lemma hqgToU_one : hqgToU ⟨⟨4,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩ = 1 := by
  have hn : (⟨⟨4,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩ : HQGold).norm16 = ⟨16, 0⟩ := rfl
  simp only [hqgToU, dif_pos hn]
  apply Subtype.ext
  ext <;> simp [HQGold.toUnitQuat, HQGold.toQuat, Z5.toReal]

private lemma hqgToU_star : ∀ x ∈ i120List, hqgToU (HQGold.starA x) = (hqgToU x)⁻¹ := by
  intro x hx
  have hnx := i120List_norm16 x hx
  have hns : (HQGold.starA x).norm16 = ⟨16, 0⟩ := by
    have hneg_sq : ∀ z : Z5, Z5.mul (Z5.neg z) (Z5.neg z) = Z5.mul z z := by
      intro z; simp [Z5.mul, Z5.neg]
    simpa [HQGold.norm16, HQGold.starA, hneg_sq] using hnx
  simp only [hqgToU, dif_pos hnx, dif_pos hns]
  apply Subtype.ext
  ext <;> simp [HQGold.toUnitQuat, HQGold.toQuat, HQGold.starA, z5_toReal_neg]

private lemma hqgToU_mul : ∀ x ∈ i120List, ∀ y ∈ i120List,
    HQGold.mulOK x y = true → HQGold.mul x y ∈ i120List →
    hqgToU (HQGold.mul x y) = hqgToU x * hqgToU y := by
  intro x hx y hy hok hmem
  have hnx := i120List_norm16 x hx
  have hny := i120List_norm16 y hy
  have hnxy := i120List_norm16 _ hmem
  simp only [hqgToU, dif_pos hnx, dif_pos hny, dif_pos hnxy]
  unfold HQGold.mulOK at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  apply Subtype.ext
  ext
  · rw [uq_mul_re]; simp only [HQGold.toUnitQuat, HQGold.toQuat, HQGold.mul]
    rw [z5_toReal_div4 ha]; simp only [HQGold.mulRaw, z5_toReal_sub, sub_div, z5_toReal_mul_quarter]
  · rw [uq_mul_imI]; simp only [HQGold.toUnitQuat, HQGold.toQuat, HQGold.mul]
    rw [z5_toReal_div4 hb]; simp only [HQGold.mulRaw, z5_toReal_sub, z5_toReal_add, sub_div, add_div, z5_toReal_mul_quarter]
  · rw [uq_mul_imJ]; simp only [HQGold.toUnitQuat, HQGold.toQuat, HQGold.mul]
    rw [z5_toReal_div4 hc]; simp only [HQGold.mulRaw, z5_toReal_sub, z5_toReal_add, sub_div, add_div, z5_toReal_mul_quarter]
  · rw [uq_mul_imK]; simp only [HQGold.toUnitQuat, HQGold.toQuat, HQGold.mul]
    rw [z5_toReal_div4 hd]; simp only [HQGold.mulRaw, z5_toReal_sub, z5_toReal_add, sub_div, add_div, z5_toReal_mul_quarter]

private lemma binaryIcosahedralElems_eq_map :
    binaryIcosahedralElems = (i120List.map hqgToU).toFinset := by
  rw [binaryIcosahedralElems, list_pmap_eq_map_total HQGold.toUnitQuat hqgToU i120List i120List_norm16
    (fun a ha => by simp [hqgToU, dif_pos ha])]

private def i120GenSteps : List (ℕ × ℕ × Bool) :=
  [(23,0,false), (113,0,true), (16,23,false), (47,23,true), (46,113,false), (77,113,true), (80,16,true),
   (79,47,false), (42,47,true), (78,46,false), (90,46,true), (44,77,false), (112,80,false), (118,80,true),
   (111,79,false), (116,79,true), (117,42,false), (70,78,true), (115,90,false), (101,90,true), (119,44,false),
   (21,44,true), (45,112,false), (26,112,true), (76,118,false), (74,111,true), (25,116,false), (37,116,true),
   (75,117,false), (6,117,true), (73,70,false), (89,70,true), (24,115,false), (36,101,false), (18,119,true),
   (2,21,false), (94,21,true), (59,45,true), (92,26,false), (51,26,true), (43,76,false), (11,76,true),
   (58,74,false), (40,74,true), (91,25,false), (53,37,false), (9,75,true), (13,6,false), (81,6,true),
   (57,73,false), (64,73,true), (39,89,false), (63,24,true), (52,36,false), (105,36,true), (12,18,false),
   (30,18,true), (14,2,false), (83,94,false), (69,59,false), (96,59,true), (114,92,false), (100,51,false),
   (3,43,true), (22,11,false), (61,11,true), (71,58,false), (104,58,true), (98,40,false), (103,91,true),
   (99,53,false), (66,53,true), (5,9,false), (108,9,true), (19,13,false), (60,81,false), (72,57,true),
   (20,64,true), (97,39,false), (84,39,true), (102,63,false), (49,52,true), (68,105,false), (95,105,true),
   (7,12,false), (110,30,false), (88,14,true), (62,83,false), (93,83,true), (33,69,true), (35,114,true),
   (38,100,false), (27,100,true), (17,3,false), (55,3,true), (4,22,false), (10,104,true), (87,98,false),
   (86,98,true), (34,103,false), (48,99,true), (29,66,false), (82,66,true), (54,108,false), (67,97,true),
   (85,84,false), (8,102,true), (50,49,false), (28,68,false), (56,110,false), (41,88,false), (65,35,false),
   (107,27,false), (32,55,false), (15,34,true), (106,29,false), (31,54,false), (1,65,true), (109,32,false)]

private def i120ClassTrees : List (ℕ × List (ℕ × ℕ × Bool)) := [
  (0, []),
  (1, []),
  (2, [(4,2,false), (25,2,true), (6,4,false), (86,4,true), (24,25,false), (37,25,true), (60,6,true),
       (85,86,false), (98,86,true), (26,24,false), (74,24,true), (36,37,false), (62,60,false), (84,85,false),
       (97,98,false), (48,26,true), (73,74,false), (38,36,false), (61,62,false), (49,62,true), (96,97,false),
       (3,97,true), (50,48,false), (72,73,false), (5,38,true), (110,61,true), (108,49,true), (7,96,true),
       (109,3,true)]),
  (8, [(10,8,true), (9,10,false), (41,10,true), (12,9,false), (27,9,true), (40,41,false), (64,12,true),
       (29,27,false), (52,27,true), (39,40,false), (14,40,true), (63,64,false), (51,64,true), (28,29,false),
       (11,39,true), (65,63,false), (53,51,false), (13,11,false), (15,53,true)]),
  (16, [(18,16,true), (17,18,false), (89,18,true), (20,17,false), (75,17,true), (88,89,false), (112,20,true),
        (77,75,false), (100,75,true), (87,88,false), (22,88,true), (111,112,false), (99,112,true), (76,77,false),
        (19,87,true), (113,111,false), (101,99,false), (21,19,false), (23,101,true)]),
  (30, [(32,30,false), (78,30,true), (31,32,false), (43,32,true), (80,78,false), (42,43,false), (79,80,false),
        (44,42,false), (91,79,true), (90,44,true), (92,91,true)]),
  (33, [(35,33,false), (57,33,true), (34,35,false), (82,35,true), (59,57,false), (81,82,false), (58,59,false),
        (83,81,false), (106,58,true), (105,83,true), (107,106,true)]),
  (45, [(47,45,false), (69,45,true), (46,47,false), (94,47,true), (71,69,false), (93,94,false), (70,71,false),
        (95,93,false), (118,70,true), (117,95,true), (119,118,true)]),
  (54, [(56,54,false), (102,54,true), (55,56,false), (67,56,true), (104,102,false), (66,67,false), (103,104,false),
        (68,66,false), (115,103,true), (114,68,true), (116,115,true)]),
]

private def i120Gen : List (HQGold × HQGold × Bool) :=
  i120GenSteps.map (fun t =>
    (i120List.getD t.1 ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, i120List.getD t.2.1 ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, t.2.2))

private def i120Classes : List (HQGold × List (HQGold × HQGold × Bool)) :=
  i120ClassTrees.map (fun p =>
    (i120List.getD p.1 ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,
     p.2.map (fun q =>
       (i120List.getD q.1 ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, i120List.getD q.2.1 ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, q.2.2))))

private lemma i120_nodup_ok : listNodup i120List = true := rfl

private lemma i120_step_ok :
    certStepOK i120List ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩⟩
      ⟨⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩,⟨1,-1⟩⟩ HQGold.mulOK HQGold.mul HQGold.starA = true := by
  unfold certStepOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, list_all_split i120List 40 _ rfl (list_all_split (i120List.drop 40) 40 _ rfl rfl)⟩

private lemma i120_gen_ok :
    certGenOK i120List ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩⟩
      ⟨⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩,⟨1,-1⟩⟩ HQGold.mul i120Gen = true := by
  unfold certGenOK
  simp only [Bool.and_eq_true]
  refine ⟨?_, list_all_split i120List 60 _ rfl rfl⟩
  rw [← List.take_append_drop 40 i120Gen]
  apply bfsTreeOK_append
  · exact rfl
  · rw [← List.take_append_drop 40 (i120Gen.drop 40)]
    apply bfsTreeOK_append
    · exact rfl
    · exact rfl

private lemma i120_cls_ok :
    certClsOK i120List ⟨⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩⟩
      ⟨⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩,⟨1,-1⟩⟩ HQGold.mul HQGold.starA i120Classes = true := rfl
private lemma i120_part_ok : certPartOK i120List i120Classes = true := rfl

private def i120Bins : List (Z5 × ℕ) :=
  [(⟨4,0⟩, 1), (⟨-4,0⟩, 1), (⟨0,0⟩, 30), (⟨2,0⟩, 20), (⟨-2,0⟩, 20),
   (⟨1,1⟩, 12), (⟨-1,1⟩, 12), (⟨1,-1⟩, 12), (⟨-1,-1⟩, 12)]

private lemma i120_bins_ok : binsOK i120List HQGold.a i120Bins = true := rfl

/-! #### Proofs of Theorems 5, 6, 7, 8 -/

theorem ade_is_concrete_subgroup_and_card (G : ADESubgroup) :
    (∃ H : Subgroup UnitQuat, ∀ q : UnitQuat, q ∈ adeElems G ↔ q ∈ H) ∧
      (adeElems G).card = G.groupOrder := by
  cases G with
  | cyclic m hm =>
    exact ⟨cyclicElems_subgroup m hm, cyclicElems_card m⟩
  | binaryDihedral n hn =>
    exact ⟨binaryDihedralElems_subgroup n hn, binaryDihedralElems_card n⟩
  | binaryTetrahedral =>
    have h := finGroupCert_sound t24List ⟨2,0,0,0⟩ ⟨-1,-1,-1,-1⟩ ⟨-1,-1,-1,1⟩
      HQ2.mulOK HQ2.mul HQ2.starA t24Gen t24Classes hq2ToU
      hq2ToU_inj hq2ToU_one hq2ToU_star hq2ToU_mul
      t24_nodup_ok t24_step_ok t24_gen_ok t24_cls_ok t24_part_ok
    rw [adeElems, binaryTetrahedralElems_eq_map]
    exact ⟨h.1, h.2.1.trans rfl⟩
  | binaryOctahedral =>
    have h := finGroupCert_sound o48List ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩⟩
      ⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩ HQSqrt2.mulOK HQSqrt2.mul HQSqrt2.starA o48Gen o48Classes hq2sToU
      hq2sToU_inj hq2sToU_one hq2sToU_star hq2sToU_mul
      o48_nodup_ok o48_step_ok o48_gen_ok o48_cls_ok o48_part_ok
    rw [adeElems, binaryOctahedralElems_eq_map]
    exact ⟨h.1, h.2.1.trans rfl⟩
  | binaryIcosahedral =>
    have h := finGroupCert_sound i120List ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩⟩
      ⟨⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩,⟨1,-1⟩⟩ HQGold.mulOK HQGold.mul HQGold.starA i120Gen i120Classes hqgToU
      hqgToU_inj hqgToU_one hqgToU_star hqgToU_mul
      i120_nodup_ok i120_step_ok i120_gen_ok i120_cls_ok i120_part_ok
    rw [adeElems, binaryIcosahedralElems_eq_map]
    exact ⟨h.1, h.2.1.trans rfl⟩

theorem binaryTetrahedral_conjClasses_and_halfTrace_bins :
    (conjClassesOf binaryTetrahedralElems).card = 7 ∧
    ((conjClassesOf binaryTetrahedralElems).val.map Finset.card = {1, 1, 6, 4, 4, 4, 4}) ∧
    (∀ r : ℕ, groupCharAvg binaryTetrahedralElems r = (1 / 24 : ℝ) * (
      chebU (1 : ℝ) r + chebU (-1 : ℝ) r + 6 * chebU (0 : ℝ) r +
      8 * chebU (1 / 2 : ℝ) r + 8 * chebU (-(1 / 2 : ℝ)) r)) := by
  have h := finGroupCert_sound t24List ⟨2,0,0,0⟩ ⟨-1,-1,-1,-1⟩ ⟨-1,-1,-1,1⟩
    HQ2.mulOK HQ2.mul HQ2.starA t24Gen t24Classes hq2ToU
    hq2ToU_inj hq2ToU_one hq2ToU_star hq2ToU_mul
    t24_nodup_ok t24_step_ok t24_gen_ok t24_cls_ok t24_part_ok
  rw [binaryTetrahedralElems_eq_map]
  refine ⟨h.2.2.1.trans rfl, h.2.2.2.1.trans (by decide), ?_⟩
  intro r
  unfold groupCharAvg
  rw [h.2.1]
  have hnod : t24List.Nodup := listNodup_sound (rfl : listNodup t24List = true)
  have hsum := finset_sum_by_bins t24List hq2ToU HQ2.a (fun a : ℤ => (a : ℝ) / 2) t24Bins r
    hnod hq2ToU_inj (fun x hx => by simp [hq2ToU, dif_pos (t24List_norm4 x hx), HQ2.toUnitQuat, HQ2.toQuat])
    t24_bins_ok
  rw [hsum]
  simp only [t24Bins, List.map, List.sum_cons, List.sum_nil, add_zero, t24List]
  norm_num; ring

theorem binaryOctahedral_conjClasses_and_halfTrace_bins :
    (conjClassesOf binaryOctahedralElems).card = 8 ∧
    ((conjClassesOf binaryOctahedralElems).val.map Finset.card = {1, 1, 6, 12, 8, 8, 6, 6}) ∧
    (∃ x y : UnitQuat, x ∈ binaryOctahedralElems ∧ y ∈ binaryOctahedralElems ∧
      x.val.re = 0 ∧ y.val.re = 0 ∧
      conjClassIn binaryOctahedralElems x ≠ conjClassIn binaryOctahedralElems y ∧
      (conjClassIn binaryOctahedralElems x).card = 6 ∧
      (conjClassIn binaryOctahedralElems y).card = 12) ∧
    (∀ r : ℕ, groupCharAvg binaryOctahedralElems r = (1 / 48 : ℝ) * (
      chebU (1 : ℝ) r + chebU (-1 : ℝ) r + 18 * chebU (0 : ℝ) r +
      8 * chebU (1 / 2 : ℝ) r + 8 * chebU (-(1 / 2 : ℝ)) r +
      6 * chebU (Real.sqrt 2 / 2) r + 6 * chebU (-(Real.sqrt 2 / 2)) r)) := by
  have h := finGroupCert_sound o48List ⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩,⟨-1,0⟩⟩
    ⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩ HQSqrt2.mulOK HQSqrt2.mul HQSqrt2.starA o48Gen o48Classes hq2sToU
    hq2sToU_inj hq2sToU_one hq2sToU_star hq2sToU_mul
    o48_nodup_ok o48_step_ok o48_gen_ok o48_cls_ok o48_part_ok
  rw [binaryOctahedralElems_eq_map]
  refine ⟨h.2.2.1.trans rfl, h.2.2.2.1.trans (by decide), ?_, ?_⟩
  · -- Exhibit the two non-conjugate re = 0 classes of sizes 6 (index 2) and 12 (index 6)
    let c6 := o48Classes.getD 2 (⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, [])
    let c12 := o48Classes.getD 6 (⟨⟨2,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩, [])
    have hc6 : c6 ∈ o48Classes := by
      have : c6 = o48Classes[2]'(by decide) := rfl
      rw [this]; exact List.getElem_mem _
    have hc12 : c12 ∈ o48Classes := by
      have : c12 = o48Classes[6]'(by decide) := rfl
      rw [this]; exact List.getElem_mem _
    have hxL : c6.1 ∈ o48List := mem_of_elem_true (rfl : o48List.elem c6.1 = true)
    have hyL : c12.1 ∈ o48List := mem_of_elem_true (rfl : o48List.elem c12.1 = true)
    have h6 := h.2.2.2.2 c6 hc6
    have h12 := h.2.2.2.2 c12 hc12
    refine ⟨hq2sToU c6.1, hq2sToU c12.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c6.1, hxL, rfl⟩),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨c12.1, hyL, rfl⟩), ?_, ?_, ?_, h6.2.trans rfl, h12.2.trans rfl⟩
    · simp only [hq2sToU, dif_pos (o48List_norm4 c6.1 hxL), HQSqrt2.toUnitQuat, HQSqrt2.toQuat]
      have hre : c6.1.a = ⟨0, 0⟩ := rfl
      rw [hre]; simp [Z2.toReal]
    · simp only [hq2sToU, dif_pos (o48List_norm4 c12.1 hyL), HQSqrt2.toUnitQuat, HQSqrt2.toQuat]
      have hre : c12.1.a = ⟨0, 0⟩ := rfl
      rw [hre]; simp [Z2.toReal]
    · intro heq
      have hmem : hq2sToU c6.1 ∈ conjClassIn (o48List.map hq2sToU).toFinset (hq2sToU c6.1) := by
        rw [h6.1, List.mem_toFinset, List.mem_map]
        exact ⟨c6.1, List.mem_cons_self, rfl⟩
      rw [heq, h12.1, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨z, hzM, hzEq⟩
      have hzL : z ∈ o48List :=
        mem_of_elem_true (List.all_eq_true.mp (rfl : (classMembers c12).all (fun u => o48List.elem u) = true) z hzM)
      have hzc : z = c6.1 := hq2sToU_inj z hzL c6.1 hxL hzEq
      rw [hzc] at hzM
      have hnot : (classMembers c12).elem c6.1 = false := rfl
      have hyes : (classMembers c12).elem c6.1 = true := List.elem_eq_true_of_mem hzM
      rw [hnot] at hyes; cases hyes
  · intro r
    unfold groupCharAvg
    rw [h.2.1]
    have hnod : o48List.Nodup := listNodup_sound (rfl : listNodup o48List = true)
    have hsum := finset_sum_by_bins o48List hq2sToU HQSqrt2.a Z2.toReal o48Bins r
      hnod hq2sToU_inj (fun x hx => by simp [hq2sToU, dif_pos (o48List_norm4 x hx), HQSqrt2.toUnitQuat, HQSqrt2.toQuat])
      o48_bins_ok
    rw [hsum]
    have hlen : (o48List.length : ℝ) = 48 := by norm_num [o48List, t24List]
    rw [hlen]
    simp only [o48Bins, List.map, List.sum_cons, List.sum_nil, add_zero, Z2.toReal]
    have h1 : (((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / 2 = (1 : ℝ) := by norm_num
    have h2 : (((-2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / 2 = (-1 : ℝ) := by norm_num
    have h3 : (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / 2 = (0 : ℝ) := by norm_num
    have h4 : (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / 2 = (1 / 2 : ℝ) := by norm_num
    have h5 : (((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2) / 2 = (-(1 / 2 : ℝ)) := by norm_num
    have h6 : (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 2) / 2 = Real.sqrt 2 / 2 := by ring
    have h7 : (((0 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 2) / 2 = -(Real.sqrt 2 / 2) := by ring
    rw [h1, h2, h3, h4, h5, h6, h7]
    ring

theorem binaryIcosahedral_conjClasses_and_halfTrace_bins :
    (conjClassesOf binaryIcosahedralElems).card = 9 ∧
    ((conjClassesOf binaryIcosahedralElems).val.map Finset.card = {1, 1, 30, 20, 20, 12, 12, 12, 12}) ∧
    (∀ r : ℕ, groupCharAvg binaryIcosahedralElems r = (1 / 120 : ℝ) * (
      chebU (1 : ℝ) r + chebU (-1 : ℝ) r + 30 * chebU (0 : ℝ) r +
      20 * chebU (1 / 2 : ℝ) r + 20 * chebU (-(1 / 2 : ℝ)) r +
      12 * chebU ((1 + Real.sqrt 5) / 4) r + 12 * chebU ((-1 + Real.sqrt 5) / 4) r +
      12 * chebU (-((-1 + Real.sqrt 5) / 4)) r + 12 * chebU (-((1 + Real.sqrt 5) / 4)) r)) := by
  have h := finGroupCert_sound i120List ⟨⟨4,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩ ⟨⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩,⟨-2,0⟩⟩
    ⟨⟨-2,0⟩,⟨-1,-1⟩,⟨0,0⟩,⟨1,-1⟩⟩ HQGold.mulOK HQGold.mul HQGold.starA i120Gen i120Classes hqgToU
    hqgToU_inj hqgToU_one hqgToU_star hqgToU_mul
    i120_nodup_ok i120_step_ok i120_gen_ok i120_cls_ok i120_part_ok
  rw [binaryIcosahedralElems_eq_map]
  refine ⟨h.2.2.1.trans rfl, h.2.2.2.1.trans (by decide), ?_⟩
  intro r
  unfold groupCharAvg
  rw [h.2.1]
  have hnod : i120List.Nodup := listNodup_sound (rfl : listNodup i120List = true)
  have hsum := finset_sum_by_bins i120List hqgToU HQGold.a Z5.toReal i120Bins r
    hnod hqgToU_inj (fun x hx => by simp [hqgToU, dif_pos (i120List_norm16 x hx), HQGold.toUnitQuat, HQGold.toQuat])
    i120_bins_ok
  rw [hsum]
  have hlen : (i120List.length : ℝ) = 120 := by
    have : i120List.length = 120 := rfl
    exact_mod_cast this
  rw [hlen]
  simp only [i120Bins, List.map, List.sum_cons, List.sum_nil, add_zero, Z5.toReal]
  have h1 : (((4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (1 : ℝ) := by norm_num
  have h2 : (((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (-1 : ℝ) := by norm_num
  have h3 : (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (0 : ℝ) := by norm_num
  have h4 : (((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (1 / 2 : ℝ) := by norm_num
  have h5 : (((-2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (-(1 / 2 : ℝ)) := by norm_num
  have h6 : (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (1 + Real.sqrt 5) / 4 := by ring
  have h7 : (((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 4 = (-1 + Real.sqrt 5) / 4 := by ring
  have h8 : (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4 = -((-1 + Real.sqrt 5) / 4) := by ring
  have h9 : (((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 5) / 4 = -((1 + Real.sqrt 5) / 4) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-! ### Section 6: Theorems 9–11 (Unified Klein–Molien Across All 5 Concrete ADE Subgroups) -/

private lemma cyclicInvDim_zero (m : ℕ) : cyclicInvDim m 0 = 1 := by
  unfold cyclicInvDim
  rw [show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.filter_singleton]
  simp

private lemma cyclicInvDim_one (m : ℕ) : cyclicInvDim m 1 = if m ∣ 1 then 2 else 0 := by
  unfold cyclicInvDim
  rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : (m : ℤ) ∣ (((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) ↔ m ∣ 1 := by
    have : (((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) := by norm_num
    rw [this]; exact Int.ofNat_dvd
  have h2 : (m : ℤ) ∣ (((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ)) ↔ m ∣ 1 := by
    have : (((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ)) = -((1 : ℕ) : ℤ) := by norm_num
    rw [this, dvd_neg]; exact Int.ofNat_dvd
  by_cases hm : m ∣ 1
  · rw [if_pos hm, if_pos (h1.mpr hm), if_pos (h2.mpr hm)]
  · rw [if_neg hm, if_neg (fun h => hm (h1.mp h)), if_neg (fun h => hm (h2.mp h))]

private lemma cyclicInvDim_add_two (m r : ℕ) :
    cyclicInvDim m (r + 2) = cyclicInvDim m r + if m ∣ (r + 2) then 2 else 0 := by
  unfold cyclicInvDim
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid :
      ∑ t ∈ Finset.range (r + 1),
        (if (m : ℤ) ∣ (((r + 2 : ℕ) : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) then 1 else 0) =
      ∑ t ∈ Finset.range (r + 1),
        (if (m : ℤ) ∣ ((r : ℤ) - 2 * (t : ℤ)) then 1 else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq : (((r + 2 : ℕ) : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) = (r : ℤ) - 2 * (t : ℤ) := by
      push_cast; ring
    rw [heq]
  have h0 : (m : ℤ) ∣ (((r + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) ↔ m ∣ (r + 2) := by
    simp only [Nat.cast_zero, mul_zero, sub_zero]; exact Int.ofNat_dvd
  have hlast : (m : ℤ) ∣ (((r + 2 : ℕ) : ℤ) - 2 * ((r + 2 : ℕ) : ℤ)) ↔ m ∣ (r + 2) := by
    have : (((r + 2 : ℕ) : ℤ) - 2 * ((r + 2 : ℕ) : ℤ)) = -(((r + 2 : ℕ) : ℤ)) := by ring
    rw [this, dvd_neg]; exact Int.ofNat_dvd
  rw [hmid]
  by_cases hd : m ∣ (r + 2)
  · simp only [if_pos hd, if_pos (h0.mpr hd), if_pos (hlast.mpr hd)]
  · simp only [if_neg hd, if_neg (fun h => hd (h0.mp h)), if_neg (fun h => hd (hlast.mp h))]

private lemma cyclicInvDim_eq_kleinCoeff (m r : ℕ) (hm : 1 ≤ m) :
    cyclicInvDim m r = kleinCoeff 2 m m r := by
  have hstep : (1 - PowerSeries.X ^ 2) * PowerSeries.mk (fun k => (cyclicInvDim m k : ℤ)) =
      2 * geomSeries (R := ℤ) m - 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul]
    simp only [PowerSeries.coeff_mk, geomSeries, PowerSeries.coeff_one]
    have h2 : PowerSeries.coeff k (2 * PowerSeries.mk (fun j => if m ∣ j then (1 : ℤ) else 0)) =
        2 * (if m ∣ k then (1 : ℤ) else 0) := by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rw [h2]
    match k with
    | 0 => simp [cyclicInvDim_zero]
    | 1 =>
      simp only [Nat.reduceLeDiff, ↓reduceIte, sub_zero, one_ne_zero, cyclicInvDim_one]
      by_cases hd : m ∣ 1 <;> simp [hd]
    | n + 2 =>
      have h2le : 2 ≤ n + 2 := Nat.le_add_left 2 n
      have hne0 : n + 2 ≠ 0 := Nat.succ_ne_zero _
      rw [if_pos h2le, if_neg hne0, sub_zero, show n + 2 - 2 = n by omega, cyclicInvDim_add_two]
      by_cases hd : m ∣ (n + 2) <;> simp [hd]
  have hF : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ m) *
      PowerSeries.mk (fun k => (cyclicInvDim m k : ℤ)) = 1 + PowerSeries.X ^ m := by
    rw [mul_comm (1 - PowerSeries.X ^ 2), mul_assoc, hstep, mul_sub, mul_one,
      mul_left_comm (1 - PowerSeries.X ^ m) (2 : PowerSeries ℤ),
      one_sub_X_pow_mul_geomSeries m hm, mul_one]
    have h2 : (2 : PowerSeries ℤ) = 1 + 1 := by norm_num
    rw [h2]; abel
  have hK : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ m) *
      kleinSeries (R := ℤ) 2 m m = 1 + PowerSeries.X ^ m :=
    kleinSeries_mul_denom 2 m m (by decide) hm
  have hD1 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ m) : PowerSeries ℤ) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (show 1 ≤ 2 by decide),
      constantCoeff_one_sub_X_pow hm, mul_one]
  have heq := powerSeries_cancel_const_one hD1 (hF.trans hK.symm)
  have hcoeff := congrArg (PowerSeries.coeff r) heq
  simp only [kleinSeries, PowerSeries.coeff_mk] at hcoeff
  exact_mod_cast hcoeff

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
    · have h4 : ¬ 4 ∣ 2 * (2 * t + 1) := by rintro ⟨q, hq⟩; omega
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
    rw [ht1, ht2]; abel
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

theorem cyclic_and_dihedral_invDim_eq_kleinCoeff :
    (∀ m r : ℕ, 1 ≤ m → cyclicInvDim m r = kleinCoeff 2 m m r) ∧
    (∀ n r : ℕ, 2 ≤ n → binaryDihedralInvDim n r = kleinCoeff 4 (2 * n) (2 * n + 2) r) :=
  ⟨fun m r hm => cyclicInvDim_eq_kleinCoeff m r hm, fun n r hn => binaryDihedralInvDim_eq_kleinCoeff n r hn⟩

/-! #### Reflective Univariate `ℤ[y]` Normalizer (Pure Kernel `rfl`, Tiny Proof Trees for `SafeVerify`) -/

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
  | one | ofNat (n : ℕ) | x | add (p q : PE) | sub (p q : PE) | mul (p q : PE) | pow (p : PE) (k : ℕ)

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

private lemma binaryTetrahedral_groupCharAvg_eq_klein (r : ℕ) :
    groupCharAvg binaryTetrahedralElems r = (kleinCoeff 6 8 12 r : ℝ) := by
  have hbins := binaryTetrahedral_conjClasses_and_halfTrace_bins.2.2
  have hS : PowerSeries.mk (groupCharAvg binaryTetrahedralElems) = PowerSeries.C (1 / 24 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      6 * chebUSeries (0 : ℝ) +
      8 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ)))) := by
    ext k
    rw [PowerSeries.coeff_mk, hbins k]
    simp only [chebUSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (6 : PowerSeries ℝ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm,
      show (8 : PowerSeries ℝ) = PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm]
    simp only [mul_add, add_assoc]
  have h24 : ((1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 8)) *
      (PowerSeries.C (24 : ℝ) * PowerSeries.mk (groupCharAvg binaryTetrahedralElems)) =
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

private lemma binaryOctahedral_groupCharAvg_eq_klein (r : ℕ) :
    groupCharAvg binaryOctahedralElems r = (kleinCoeff 8 12 18 r : ℝ) := by
  have hbins := binaryOctahedral_conjClasses_and_halfTrace_bins.2.2.2
  have hS : PowerSeries.mk (groupCharAvg binaryOctahedralElems) = PowerSeries.C (1 / 48 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      18 * chebUSeries (0 : ℝ) +
      8 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ))) +
      6 * (chebUSeries (Real.sqrt 2 / 2) + chebUSeries (-(Real.sqrt 2 / 2)))) := by
    ext k
    rw [PowerSeries.coeff_mk, hbins k]
    simp only [chebUSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (18 : PowerSeries ℝ) = PowerSeries.C 18 from (map_ofNat PowerSeries.C 18).symm,
      show (8 : PowerSeries ℝ) = PowerSeries.C 8 from (map_ofNat PowerSeries.C 8).symm,
      show (6 : PowerSeries ℝ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm]
    simp only [mul_add, add_assoc]
  have h48 : ((1 - PowerSeries.X ^ 8) * (1 - PowerSeries.X ^ 12)) *
      (PowerSeries.C (48 : ℝ) * PowerSeries.mk (groupCharAvg binaryOctahedralElems)) =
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

private lemma binaryIcosahedral_groupCharAvg_eq_klein (r : ℕ) :
    groupCharAvg binaryIcosahedralElems r = (kleinCoeff 12 20 30 r : ℝ) := by
  have hbins := binaryIcosahedral_conjClasses_and_halfTrace_bins.2.2
  have hS : PowerSeries.mk (groupCharAvg binaryIcosahedralElems) = PowerSeries.C (1 / 120 : ℝ) * (
      (chebUSeries (1 : ℝ) + chebUSeries (-1 : ℝ)) +
      30 * chebUSeries (0 : ℝ) +
      20 * (chebUSeries (1 / 2 : ℝ) + chebUSeries (-(1 / 2 : ℝ))) +
      12 * ((chebUSeries ((1 + Real.sqrt 5) / 4) + chebUSeries (-((1 + Real.sqrt 5) / 4))) +
            (chebUSeries ((-1 + Real.sqrt 5) / 4) + chebUSeries (-((-1 + Real.sqrt 5) / 4))))) := by
    ext k
    rw [PowerSeries.coeff_mk, hbins k]
    simp only [chebUSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show (30 : PowerSeries ℝ) = PowerSeries.C 30 from (map_ofNat PowerSeries.C 30).symm,
      show (20 : PowerSeries ℝ) = PowerSeries.C 20 from (map_ofNat PowerSeries.C 20).symm,
      show (12 : PowerSeries ℝ) = PowerSeries.C 12 from (map_ofNat PowerSeries.C 12).symm]
    congr 1
    simp only [mul_add, add_assoc]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    rw [add_comm (12 * chebU (-((-1 + Real.sqrt 5) / 4)) k),
      add_left_comm (12 * chebU ((-1 + Real.sqrt 5) / 4) k)]
  have h120 : ((1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 20)) *
      (PowerSeries.C (120 : ℝ) * PowerSeries.mk (groupCharAvg binaryIcosahedralElems)) =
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

theorem ade_groupCharAvg_eq_kleinCoeff (G : ADESubgroup) (r : ℕ) :
    groupCharAvg (adeElems G) r = (G.kleinDim r : ℝ) := by
  cases G with
  | cyclic m hm =>
    rw [adeElems, ADESubgroup.kleinDim, ADESubgroup.kleinDegrees, cyclicElems_groupCharAvg m r hm,
      cyclicInvDim_eq_kleinCoeff m r hm]
  | binaryDihedral n hn =>
    rw [adeElems, ADESubgroup.kleinDim, ADESubgroup.kleinDegrees, binaryDihedralElems_groupCharAvg n r hn,
      binaryDihedralInvDim_eq_kleinCoeff n r hn]
  | binaryTetrahedral =>
    exact binaryTetrahedral_groupCharAvg_eq_klein r
  | binaryOctahedral =>
    exact binaryOctahedral_groupCharAvg_eq_klein r
  | binaryIcosahedral =>
    exact binaryIcosahedral_groupCharAvg_eq_klein r

theorem ade_assembled_bar_eq_klein_mults (G : ADESubgroup) (k : ℕ) :
    groupCurlMultNeg (adeElems G) k = (((k + 3) * G.kleinDim k : ℕ) : ℝ) ∧
    groupCurlMultPos (adeElems G) k = (((k + 1) * G.kleinDim (k + 2) : ℕ) : ℝ) ∧
    groupScalarMult (adeElems G) k = (((k + 1) * G.kleinDim k : ℕ) : ℝ) := by
  have hbar := assembled_bar_series_eq_groupCharAvg (adeElems G) k
  refine ⟨?_, ?_, ?_⟩
  · rw [hbar.1, ade_groupCharAvg_eq_kleinCoeff]; push_cast; rfl
  · rw [hbar.2, ade_groupCharAvg_eq_kleinCoeff]; push_cast; rfl
  · unfold groupScalarMult; rw [ade_groupCharAvg_eq_kleinCoeff]; push_cast; rfl

/-! ### Section 7: Theorems 12–17 (Complete Spectral Tables, Global ADE Extremality, and Exhaustive `2I*` Spectrum) -/

private lemma cyclicInvDim_two_pos (m : ℕ) : 0 < cyclicInvDim m 2 := by
  unfold cyclicInvDim
  apply Finset.card_pos.mpr
  exact ⟨1, by simp⟩

private lemma cyclicInvDim_two_of_ge_three (m : ℕ) (hm : 3 ≤ m) : cyclicInvDim m 2 = 1 := by
  unfold cyclicInvDim
  rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ¬ (m : ℤ) ∣ (((2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) := by
    rintro ⟨q, hq⟩
    have hq' : (m : ℤ) * q = 2 := by push_cast at hq; linarith
    have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hpos : (0 : ℤ) < q := by nlinarith
    nlinarith
  have h1 : (m : ℤ) ∣ (((2 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ)) := by simp
  have h2 : ¬ (m : ℤ) ∣ (((2 : ℕ) : ℤ) - 2 * ((2 : ℕ) : ℤ)) := by
    rintro ⟨q, hq⟩
    have hq' : (m : ℤ) * (-q) = 2 := by push_cast at hq; linarith
    have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hpos : (0 : ℤ) < -q := by nlinarith
    nlinarith
  rw [if_neg h0, if_pos h1, if_neg h2]

private lemma cyclicInvDim_one_of_ge_two (m : ℕ) (hm : 2 ≤ m) : cyclicInvDim m 1 = 0 := by
  rw [cyclicInvDim_one]
  have hnd : ¬ m ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  rw [if_neg hnd]

theorem ade_universal_ground_neg_triplet (G : ADESubgroup) :
    groupCurlMultNeg (adeElems G) 0 = 3 := by
  rw [(ade_assembled_bar_eq_klein_mults G 0).1]
  have hk0 : G.kleinDim 0 = 1 := by
    cases G with
    | cyclic m hm =>
      rw [ADESubgroup.kleinDim, ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 0 hm, cyclicInvDim_zero]
    | binaryDihedral n hn =>
      rw [ADESubgroup.kleinDim, ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n 0 hn]
      simp [binaryDihedralInvDim]
    | binaryTetrahedral => decide
    | binaryOctahedral => decide
    | binaryIcosahedral => decide
  rw [hk0]; norm_num

theorem ade_chiral_gap_iff_nonCyclic (G : ADESubgroup) :
    groupCurlMultPos (adeElems G) 0 = 0 ↔ G.isNonCyclic := by
  rw [(ade_assembled_bar_eq_klein_mults G 0).2.1]
  cases G with
  | cyclic m hm =>
    simp only [ADESubgroup.isNonCyclic, Nat.zero_add, one_mul, Nat.cast_eq_zero, iff_false]
    rw [ADESubgroup.kleinDim, ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 2 hm]
    exact Nat.ne_of_gt (cyclicInvDim_two_pos m)
  | binaryDihedral n hn =>
    have hdiv : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
    simp only [ADESubgroup.isNonCyclic, iff_true, ADESubgroup.kleinDim, ADESubgroup.kleinDegrees,
      ← binaryDihedralInvDim_eq_kleinCoeff n 2 hn]
    simp [binaryDihedralInvDim, hdiv]
  | binaryTetrahedral =>
    simp only [ADESubgroup.isNonCyclic, iff_true]
    have h : (0 + 1) * ADESubgroup.kleinDim .binaryTetrahedral 2 = 0 := by decide
    rw [h]; norm_num
  | binaryOctahedral =>
    simp only [ADESubgroup.isNonCyclic, iff_true]
    have h : (0 + 1) * ADESubgroup.kleinDim .binaryOctahedral 2 = 0 := by decide
    rw [h]; norm_num
  | binaryIcosahedral =>
    simp only [ADESubgroup.isNonCyclic, iff_true]
    have h : (0 + 1) * ADESubgroup.kleinDim .binaryIcosahedral 2 = 0 := by decide
    rw [h]; norm_num

private lemma nat_cast_zero_of_eq {n : ℕ} (h : n = 0) : (n : ℝ) = 0 := by rw [h]; norm_num

theorem ade_exact_first_pos_curl_table :
    groupCurlMultPos (adeElems (.cyclic 1 (by decide))) 0 = 3 ∧
    groupCurlMultPos (adeElems (.cyclic 2 (by decide))) 0 = 3 ∧
    (∀ m (hm : 3 ≤ m), groupCurlMultPos (adeElems (.cyclic m (by omega))) 0 = 1) ∧
    (groupCurlMultPos (adeElems (.binaryDihedral 2 (by decide))) 2 = 6 ∧
      ∀ k < 2, groupCurlMultPos (adeElems (.binaryDihedral 2 (by decide))) k = 0) ∧
    (∀ n (hn : 3 ≤ n), groupCurlMultPos (adeElems (.binaryDihedral n (by omega))) 2 = 3 ∧
      ∀ k < 2, groupCurlMultPos (adeElems (.binaryDihedral n (by omega))) k = 0) ∧
    (groupCurlMultPos (adeElems .binaryTetrahedral) 4 = 5 ∧
      ∀ k < 4, groupCurlMultPos (adeElems .binaryTetrahedral) k = 0) ∧
    (groupCurlMultPos (adeElems .binaryOctahedral) 6 = 7 ∧
      ∀ k < 6, groupCurlMultPos (adeElems .binaryOctahedral) k = 0) ∧
    (groupCurlMultPos (adeElems .binaryIcosahedral) 10 = 11 ∧
      ∀ k < 10, groupCurlMultPos (adeElems .binaryIcosahedral) k = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(ade_assembled_bar_eq_klein_mults (.cyclic 1 (by decide)) 0).2.1]
    have h : (0 + 1) * ADESubgroup.kleinDim (.cyclic 1 (by decide)) 2 = 3 := by decide
    rw [h]; norm_num
  · rw [(ade_assembled_bar_eq_klein_mults (.cyclic 2 (by decide)) 0).2.1]
    have h : (0 + 1) * ADESubgroup.kleinDim (.cyclic 2 (by decide)) 2 = 3 := by decide
    rw [h]; norm_num
  · intro m hm
    rw [(ade_assembled_bar_eq_klein_mults (.cyclic m (by omega)) 0).2.1, ADESubgroup.kleinDim,
      ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 2 (by omega),
      cyclicInvDim_two_of_ge_three m hm]
    norm_num
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral 2 (by decide)) 2).2.1]
      have h : (2 + 1) * ADESubgroup.kleinDim (.binaryDihedral 2 (by decide)) 4 = 6 := by decide
      rw [h]; norm_num
    · intro k hk
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral 2 (by decide)) k).2.1]
      match k with
      | 0 => exact nat_cast_zero_of_eq (by decide)
      | 1 => exact nat_cast_zero_of_eq (by decide)
      | k + 2 => omega
  · intro n hn
    refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n (by omega)) 2).2.1, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n 4 (by omega)]
      have hdiv : 2 / n = 0 := Nat.div_eq_of_lt (by omega)
      simp [binaryDihedralInvDim, hdiv]
    · intro k hk
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n (by omega)) k).2.1, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n (k + 2) (by omega)]
      match k with
      | 0 =>
        have hdiv : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
        simp [binaryDihedralInvDim, hdiv]
      | 1 => simp [binaryDihedralInvDim]
      | k + 2 => omega
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryTetrahedral 4).2.1]
      have h : (4 + 1) * ADESubgroup.kleinDim .binaryTetrahedral 6 = 5 := by decide
      rw [h]; norm_num
    · intro k hk
      rw [(ade_assembled_bar_eq_klein_mults .binaryTetrahedral k).2.1]
      have h : (List.range 4).all (fun j => (j + 1) * kleinCoeff 6 8 12 (j + 2) == 0) = true := rfl
      exact nat_cast_zero_of_eq (beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)))
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryOctahedral 6).2.1]
      have h : (6 + 1) * ADESubgroup.kleinDim .binaryOctahedral 8 = 7 := by decide
      rw [h]; norm_num
    · intro k hk
      rw [(ade_assembled_bar_eq_klein_mults .binaryOctahedral k).2.1]
      have h : (List.range 6).all (fun j => (j + 1) * kleinCoeff 8 12 18 (j + 2) == 0) = true := rfl
      exact nat_cast_zero_of_eq (beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)))
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral 10).2.1]
      have h : (10 + 1) * ADESubgroup.kleinDim .binaryIcosahedral 12 = 11 := by decide
      rw [h]; norm_num
    · intro k hk
      rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral k).2.1]
      have h : (List.range 10).all (fun j => (j + 1) * kleinCoeff 12 20 30 (j + 2) == 0) = true := rfl
      exact nat_cast_zero_of_eq (beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)))

theorem ade_exact_first_scalar_table :
    (groupScalarMult (adeElems (.cyclic 1 (by decide))) 1 = 4) ∧
    (groupScalarMult (adeElems (.cyclic 2 (by decide))) 2 = 9 ∧
      groupScalarMult (adeElems (.cyclic 2 (by decide))) 1 = 0) ∧
    (∀ m (hm : 3 ≤ m), groupScalarMult (adeElems (.cyclic m (by omega))) 2 = 3 ∧
      groupScalarMult (adeElems (.cyclic m (by omega))) 1 = 0) ∧
    (groupScalarMult (adeElems (.binaryDihedral 2 (by decide))) 4 = 10 ∧
      ∀ r, 0 < r → r < 4 → groupScalarMult (adeElems (.binaryDihedral 2 (by decide))) r = 0) ∧
    (∀ n (hn : 3 ≤ n), groupScalarMult (adeElems (.binaryDihedral n (by omega))) 4 = 5 ∧
      ∀ r, 0 < r → r < 4 → groupScalarMult (adeElems (.binaryDihedral n (by omega))) r = 0) ∧
    (groupScalarMult (adeElems .binaryTetrahedral) 6 = 7 ∧
      ∀ r, 0 < r → r < 6 → groupScalarMult (adeElems .binaryTetrahedral) r = 0) ∧
    (groupScalarMult (adeElems .binaryOctahedral) 8 = 9 ∧
      ∀ r, 0 < r → r < 8 → groupScalarMult (adeElems .binaryOctahedral) r = 0) ∧
    (groupScalarMult (adeElems .binaryIcosahedral) 12 = 13 ∧
      ∀ r, 0 < r → r < 12 → groupScalarMult (adeElems .binaryIcosahedral) r = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(ade_assembled_bar_eq_klein_mults (.cyclic 1 (by decide)) 1).2.2]
    have h : (1 + 1) * ADESubgroup.kleinDim (.cyclic 1 (by decide)) 1 = 4 := by decide
    rw [h]; norm_num
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.cyclic 2 (by decide)) 2).2.2]
      have h : (2 + 1) * ADESubgroup.kleinDim (.cyclic 2 (by decide)) 2 = 9 := by decide
      rw [h]; norm_num
    · rw [(ade_assembled_bar_eq_klein_mults (.cyclic 2 (by decide)) 1).2.2]
      exact nat_cast_zero_of_eq (by decide)
  · intro m hm
    refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.cyclic m (by omega)) 2).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 2 (by omega),
        cyclicInvDim_two_of_ge_three m hm]
      norm_num
    · rw [(ade_assembled_bar_eq_klein_mults (.cyclic m (by omega)) 1).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 1 (by omega),
        cyclicInvDim_one_of_ge_two m (by omega)]
      norm_num
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral 2 (by decide)) 4).2.2]
      have h : (4 + 1) * ADESubgroup.kleinDim (.binaryDihedral 2 (by decide)) 4 = 10 := by decide
      rw [h]; norm_num
    · intro r hr0 hr4
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral 2 (by decide)) r).2.2]
      match r with
      | 0 => omega
      | 1 => exact nat_cast_zero_of_eq (by decide)
      | 2 => exact nat_cast_zero_of_eq (by decide)
      | 3 => exact nat_cast_zero_of_eq (by decide)
      | r + 4 => omega
  · intro n hn
    refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n (by omega)) 4).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n 4 (by omega)]
      have hdiv : 2 / n = 0 := Nat.div_eq_of_lt (by omega)
      simp [binaryDihedralInvDim, hdiv]
    · intro r hr0 hr4
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n (by omega)) r).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n r (by omega)]
      match r with
      | 0 => omega
      | 1 => simp [binaryDihedralInvDim]
      | 2 =>
        have hdiv : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
        simp [binaryDihedralInvDim, hdiv]
      | 3 => simp [binaryDihedralInvDim]
      | r + 4 => omega
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryTetrahedral 6).2.2]
      have h : (6 + 1) * ADESubgroup.kleinDim .binaryTetrahedral 6 = 7 := by decide
      rw [h]; norm_num
    · intro r hr0 hr6
      rw [(ade_assembled_bar_eq_klein_mults .binaryTetrahedral r).2.2]
      have h : (List.range 6).all (fun j => j == 0 || (j + 1) * kleinCoeff 6 8 12 j == 0) = true := rfl
      have hstep := List.all_eq_true.mp h r (List.mem_range.mpr hr6)
      simp only [Bool.or_eq_true, beq_iff_eq] at hstep
      rcases hstep with h0 | hz
      · omega
      · exact nat_cast_zero_of_eq hz
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryOctahedral 8).2.2]
      have h : (8 + 1) * ADESubgroup.kleinDim .binaryOctahedral 8 = 9 := by decide
      rw [h]; norm_num
    · intro r hr0 hr8
      rw [(ade_assembled_bar_eq_klein_mults .binaryOctahedral r).2.2]
      have h : (List.range 8).all (fun j => j == 0 || (j + 1) * kleinCoeff 8 12 18 j == 0) = true := rfl
      have hstep := List.all_eq_true.mp h r (List.mem_range.mpr hr8)
      simp only [Bool.or_eq_true, beq_iff_eq] at hstep
      rcases hstep with h0 | hz
      · omega
      · exact nat_cast_zero_of_eq hz
  · refine ⟨?_, ?_⟩
    · rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral 12).2.2]
      have h : (12 + 1) * ADESubgroup.kleinDim .binaryIcosahedral 12 = 13 := by decide
      rw [h]; norm_num
    · intro r hr0 hr12
      rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral r).2.2]
      have h : (List.range 12).all (fun j => j == 0 || (j + 1) * kleinCoeff 12 20 30 j == 0) = true := rfl
      have hstep := List.all_eq_true.mp h r (List.mem_range.mpr hr12)
      simp only [Bool.or_eq_true, beq_iff_eq] at hstep
      rcases hstep with h0 | hz
      · omega
      · exact nat_cast_zero_of_eq hz

theorem ade_global_extremality_curl_and_scalar :
    (∀ G : ADESubgroup, ∃ k ≤ 10, 0 < groupCurlMultPos (adeElems G) k) ∧
    (∀ G : ADESubgroup, (∀ k < 10, groupCurlMultPos (adeElems G) k = 0) ↔ G = .binaryIcosahedral) ∧
    (∀ G : ADESubgroup, ∃ r, 0 < r ∧ r ≤ 12 ∧ 0 < groupScalarMult (adeElems G) r) ∧
    (∀ G : ADESubgroup, (∀ r, 0 < r → r < 12 → groupScalarMult (adeElems G) r = 0) ↔ G = .binaryIcosahedral) := by
  have htCurl := ade_exact_first_pos_curl_table
  have htScal := ade_exact_first_scalar_table
  have hNonIcoCurl : ∀ G : ADESubgroup, G ≠ .binaryIcosahedral → ∃ k < 10, 0 < groupCurlMultPos (adeElems G) k := by
    intro G hne
    cases G with
    | cyclic m hm =>
      refine ⟨0, by decide, ?_⟩
      rw [(ade_assembled_bar_eq_klein_mults (.cyclic m hm) 0).2.1, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 2 hm]
      have hp : 0 < (0 + 1) * cyclicInvDim m 2 := by simpa using cyclicInvDim_two_pos m
      exact_mod_cast hp
    | binaryDihedral n hn =>
      refine ⟨2, by decide, ?_⟩
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n hn) 2).2.1, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n 4 hn]
      simp [binaryDihedralInvDim]; positivity
    | binaryTetrahedral => exact ⟨4, by decide, by rw [htCurl.2.2.2.2.2.1.1]; norm_num⟩
    | binaryOctahedral => exact ⟨6, by decide, by rw [htCurl.2.2.2.2.2.2.1.1]; norm_num⟩
    | binaryIcosahedral => exact absurd rfl hne
  have hNonIcoScal : ∀ G : ADESubgroup, G ≠ .binaryIcosahedral →
      ∃ r, 0 < r ∧ r < 12 ∧ 0 < groupScalarMult (adeElems G) r := by
    intro G hne
    cases G with
    | cyclic m hm =>
      refine ⟨2, by decide, by decide, ?_⟩
      rw [(ade_assembled_bar_eq_klein_mults (.cyclic m hm) 2).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← cyclicInvDim_eq_kleinCoeff m 2 hm]
      have hp : 0 < (2 + 1) * cyclicInvDim m 2 := Nat.mul_pos (by decide) (cyclicInvDim_two_pos m)
      exact_mod_cast hp
    | binaryDihedral n hn =>
      refine ⟨4, by decide, by decide, ?_⟩
      rw [(ade_assembled_bar_eq_klein_mults (.binaryDihedral n hn) 4).2.2, ADESubgroup.kleinDim,
        ADESubgroup.kleinDegrees, ← binaryDihedralInvDim_eq_kleinCoeff n 4 hn]
      simp [binaryDihedralInvDim]; positivity
    | binaryTetrahedral => exact ⟨6, by decide, by decide, by rw [htScal.2.2.2.2.2.1.1]; norm_num⟩
    | binaryOctahedral => exact ⟨8, by decide, by decide, by rw [htScal.2.2.2.2.2.2.1.1]; norm_num⟩
    | binaryIcosahedral => exact absurd rfl hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    by_cases hG : G = .binaryIcosahedral
    · subst hG; exact ⟨10, le_rfl, by rw [htCurl.2.2.2.2.2.2.2.1]; norm_num⟩
    · rcases hNonIcoCurl G hG with ⟨k, hk, hpos⟩
      exact ⟨k, le_of_lt hk, hpos⟩
  · intro G
    constructor
    · intro hall
      by_contra hne
      rcases hNonIcoCurl G hne with ⟨k, hk, hpos⟩
      linarith [hall k hk]
    · rintro rfl
      exact htCurl.2.2.2.2.2.2.2.2
  · intro G
    by_cases hG : G = .binaryIcosahedral
    · subst hG; exact ⟨12, by decide, le_rfl, by rw [htScal.2.2.2.2.2.2.2.1]; norm_num⟩
    · rcases hNonIcoScal G hG with ⟨r, hr0, hr12, hpos⟩
      exact ⟨r, hr0, le_of_lt hr12, hpos⟩
  · intro G
    constructor
    · intro hall
      by_contra hne
      rcases hNonIcoScal G hne with ⟨r, hr0, hr12, hpos⟩
      linarith [hall r hr0 hr12]
    · rintro rfl
      exact htScal.2.2.2.2.2.2.2.2

theorem poincare_complete_curl_spectrum_le_22 :
    (∀ k ≤ 20, groupCurlMultNeg (adeElems .binaryIcosahedral) k =
      if k = 0 then 3 else if k = 12 then 15 else if k = 20 then 23 else 0) ∧
    (∀ k ≤ 20, groupCurlMultPos (adeElems .binaryIcosahedral) k =
      if k = 10 then 11 else if k = 18 then 19 else 0) := by
  constructor
  · intro k hk
    rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral k).1]
    have hcheck : (List.range 21).all (fun j =>
        (j + 3) * kleinCoeff 12 20 30 j ==
          (if j = 0 then 3 else if j = 12 then 15 else if j = 20 then 23 else 0)) = true := rfl
    have heq : (k + 3) * kleinCoeff 12 20 30 k =
        (if k = 0 then 3 else if k = 12 then 15 else if k = 20 then 23 else 0) :=
      beq_iff_eq.mp (List.all_eq_true.mp hcheck k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
    change (((k + 3) * kleinCoeff 12 20 30 k : ℕ) : ℝ) = _
    rw [heq]
    split_ifs <;> norm_num
  · intro k hk
    rw [(ade_assembled_bar_eq_klein_mults .binaryIcosahedral k).2.1]
    have hcheck : (List.range 21).all (fun j =>
        (j + 1) * kleinCoeff 12 20 30 (j + 2) ==
          (if j = 10 then 11 else if j = 18 then 19 else 0)) = true := rfl
    have heq : (k + 1) * kleinCoeff 12 20 30 (k + 2) =
        (if k = 10 then 11 else if k = 18 then 19 else 0) :=
      beq_iff_eq.mp (List.all_eq_true.mp hcheck k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
    change (((k + 1) * kleinCoeff 12 20 30 (k + 2) : ℕ) : ℝ) = _
    rw [heq]
    split_ifs <;> norm_num

end PhysicsLab.EMGeometry.EM004b
