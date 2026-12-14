import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basis

/-!
# Adding a scalar plus a rank-one factor to a transfer

The readout φ has a splitting element P, meaning φ(XPY) = φ(X)φ(Y).
Compare the resolvent R of V at az with the resolvent S of VT at z, where
T = aI + bP. Right multiplication of every insertion by T changes both
endpoint observations by exactly the same scalar. All formulas are cleared
identities over commutative base rings. No dimension or spectral assumptions
are used.
-/

namespace H1Methods.RankOneTransfer

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

def Resolvent (z : K) (V R : A) : Prop :=
  (1 - z • V) * R = 1 ∧ R * (1 - z • V) = 1

def update (a b : K) (P : A) : A := a • (1 : A) + b • P

variable {a b z : K} {V R S P : A} {φ : A →ₗ[K] K}

/-- The two resolvent identities with the perturbation left unexpanded. -/
theorem expand (hr : Resolvent (z*a) V R) (hs : Resolvent z (V * update a b P) S) :
    S = R + (z*b) • (R * V * P * S) ∧ S = R + (z*b) • (S * V * P * R) := by
  have he : 1 - (z*a) • V = 1 - z • (V * update a b P) + (z*b) • (V * P) := by
    rw [update, mul_add, mul_smul_comm, mul_one, mul_smul_comm, smul_add, smul_smul,
      smul_smul, ← sub_sub, sub_add_cancel]
  constructor
  · calc
      S = R * (1 - (z*a) • V) * S := by rw [hr.2, one_mul]
      _ = _ := by
        rw [he, mul_add, add_mul, mul_assoc R (1 - _), hs.1, mul_one,
          mul_smul_comm, smul_mul_assoc, ← mul_assoc R V]
  · calc
      S = S * ((1 - (z*a) • V) * R) := by rw [hr.1, mul_one]
      _ = _ := by
        rw [he, add_mul, mul_add, ← mul_assoc S (1 - _), hs.2, one_mul,
          smul_mul_assoc, mul_smul_comm, ← mul_assoc S, ← mul_assoc S V]

theorem endpoint (unit : φ 1 = 1) (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (a b : K) (X : A) : φ (X * update a b P) = (a+b) * φ X := by
  have h := split X 1
  rw [mul_one, unit, mul_one] at h
  rw [update, mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add,
    map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, add_mul]

/-- A mark at the left endpoint. -/
theorem front (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (hr : Resolvent (z*a) V R) (hs : Resolvent z (V * update a b P) S) (C : A) :
    φ (C * update a b P * S) = (a + b * φ S) * φ (C * R) := by
  have hR : R = 1 + (z*a) • (R * V) := by
    have h := hr.2
    rw [mul_sub, mul_one, mul_smul_comm] at h
    exact sub_eq_iff_eq_add.mp h
  have ht : update a b P * S = a • R + b • (R * P * S) := by
    calc
      _ = a • S + b • (P * S) := by rw [update, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
      _ = _ := by
        conv_lhs => lhs; rw [(expand hr hs).1]
        conv_rhs => rhs; rw [hR]
        rw [smul_add, add_mul, one_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add,
          smul_smul, smul_smul, show a * (z*b) = b * (z*a) by ring, add_assoc, add_comm _ (b • _)]
  rw [mul_assoc, ht, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc C (R * P),
    ← mul_assoc C R P, map_add, map_smul, map_smul, split, smul_eq_mul, smul_eq_mul]
  ring

/-- A mark at the right endpoint has the very same multiplier. -/
theorem back (unit : φ 1 = 1) (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (hr : Resolvent (z*a) V R) (hs : Resolvent z (V * update a b P) S) (C : A) :
    φ (S * (C * update a b P)) = (a + b * φ S) * φ (R * C) := by
  have hS : φ S = 1 + z * ((a+b) * φ (S * V)) := by
    have h := hs.2
    rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc] at h
    conv_lhs => rw [sub_eq_iff_eq_add.mp h]
    rw [map_add, map_smul, unit, smul_eq_mul, endpoint unit split]
  have hC : φ (S * C) = φ (R * C) + z*b * (φ (S * V) * φ (R * C)) := by
    conv_lhs => rw [(expand hr hs).2]
    rw [add_mul, smul_mul_assoc, mul_assoc _ R C, map_add, map_smul, smul_eq_mul, split]
  rw [← mul_assoc, endpoint unit split, hC, hS]
  ring

def current (φ : A →ₗ[K] K) (R B : A) : K := φ (R * B - B * R)

def drift (φ : A →ₗ[K] K) (R V : A) : K := φ V * φ R - φ (R * V)

/-- The same scalar controls the total count, the signed current and the loss.
The count has an extra factor accounting for the unmarked end. -/
theorem joint (unit : φ 1 = 1) (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (hr : Resolvent (z*a) V R) (hs : Resolvent z (V * update a b P) S) (B : A) :
    (a+b) * φ S = (a + b * φ S) * φ R ∧
    current φ S (B * update a b P) = (a + b * φ S) * current φ R B ∧
    drift φ S (V * update a b P) = (a + b * φ S) * drift φ R V := by
  have h := back unit split hr hs 1
  rw [one_mul, mul_one, endpoint unit split] at h
  refine ⟨h, ?_, ?_⟩
  · rw [current, current, map_sub, map_sub, back unit split hr hs, front split hr hs, mul_sub]
  · rw [drift, drift, endpoint unit split, back unit split hr hs,
      mul_comm (a+b), mul_assoc (φ V), h]
    ring

/-- Under a nondegenerate update every proposed proportionality is preserved
and reflected. In particular a failed scalar law cannot be repaired this way. -/
theorem invariant [IsDomain K] (unit : φ 1 = 1)
    (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (hr : Resolvent (z*a) V R) (hs : Resolvent z (V * update a b P) S)
    (ha : a ≠ 0) (hab : a+b ≠ 0) (B : A) (c : K) :
    current φ S (B * update a b P) = c * drift φ S (V * update a b P) ↔
    current φ R B = c * drift φ R V := by
  obtain ⟨hg, hi, hd⟩ := joint unit split hr hs B
  have hne : a + b * φ S ≠ 0 := by
    intro h
    rw [h, zero_mul] at hg
    have h0 := (mul_eq_zero.mp hg).resolve_left hab
    rw [h0, mul_zero, add_zero] at h
    exact ha h
  rw [hi, hd, mul_left_comm c, mul_right_inj' hne]

/-- The splitting hypothesis holds for the corner readout in every finite dimension. -/
theorem corner {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (X Y : Matrix ι ι K) :
    (X * Matrix.single i i (1 : K) * Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro j _ hji
    rw [Matrix.mul_single_apply_of_ne (1 : K) i i i j hji X, zero_mul]
  · simp

end H1Methods.RankOneTransfer
