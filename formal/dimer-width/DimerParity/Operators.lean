import DimerStrip
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing

/-!
Creation inserts an occupied site into a boundary mask. Lowering removes it.
Over a field of characteristic two, the commutator of the two weighted sums
is their ordinary bilinear pairing times the identity.
-/
open Finset
open scoped Classical
noncomputable section
namespace DimerStrip.Parity

abbrev State (ι K : Type) := Finset ι → K
abbrev Op (ι K : Type) [Field K] := Module.End K (State ι K)

variable {ι K : Type} [Field K] [DecidableEq ι]

def X (i : ι) : Op ι K where
  toFun v A := if i ∈ A then v (A.erase i) else 0
  map_add' := by intros; funext A; split <;> simp_all
  map_smul' := by intros; funext A; split <;> simp_all

def D (i : ι) : Op ι K where
  toFun v A := if i ∈ A then 0 else v (insert i A)
  map_add' := by intros; funext A; split <;> simp_all
  map_smul' := by intros; funext A; split <;> simp_all

@[simp] theorem X_apply (i : ι) (v : State ι K) (A : Finset ι) :
    X i v A = if i ∈ A then v (A.erase i) else 0 := rfl
@[simp] theorem D_apply (i : ι) (v : State ι K) (A : Finset ι) :
    D i v A = if i ∈ A then 0 else v (insert i A) := rfl

theorem XX (i j : ι) : (X i : Op ι K) * X j = X j * X i := by
  by_cases h : i = j
  · rw [h]
  apply LinearMap.ext; intro v; funext A
  simp only [Module.End.mul_apply, X_apply, mem_erase, h, Ne.symm h,
    ne_eq, not_false_eq_true, true_and, erase_right_comm (s := A) (a := i) (b := j)]
  split_ifs <;> rfl

theorem Xsq (i : ι) : (X i : Op ι K) * X i = 0 := by
  apply LinearMap.ext; intro v; funext A
  simp

variable [CharP K 2]

theorem DX (i j : ι) : (D i : Op ι K) * X j =
    X j * D i + (if i = j then (1 : Op ι K) else 0) := by
  by_cases h : i = j
  · subst j
    apply LinearMap.ext; intro v; funext A
    by_cases ha : i ∈ A <;> simp [ha, insert_erase, CharTwo.add_self_eq_zero]
  apply LinearMap.ext; intro v; funext A
  simp only [Module.End.mul_apply, D_apply, X_apply, mem_erase, mem_insert, h,
    Ne.symm h, ne_eq, not_false_eq_true, true_and, false_or, if_false, add_zero,
    erase_insert_of_ne h]
  split_ifs <;> rfl

variable [Fintype ι]

def J : Op ι K where
  toFun v A := v Aᶜ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [CharP K 2] in
theorem JJ : (J : Op ι K) * J = 1 := by
  apply LinearMap.ext; intro v; funext A
  change v (Aᶜ)ᶜ = v A
  simp

omit [CharP K 2] in
theorem JD (i : ι) : (J : Op ι K) * D i = X i * J := by
  apply LinearMap.ext; intro v; funext A
  change D i v Aᶜ = if i ∈ A then v (A.erase i)ᶜ else 0
  have : (A.erase i)ᶜ = insert i Aᶜ := by ext; simp
  by_cases h : i ∈ A <;> simp [this, h]

omit [CharP K 2] in
theorem JX (i : ι) : (J : Op ι K) * X i = D i * J := by
  calc
    _ = J * X i * (J * J) := by rw [JJ, mul_one]
    _ = J * (X i * J) * J := by simp only [mul_assoc]
    _ = _ := by rw [← JD, ← mul_assoc, JJ, one_mul]

def create (u : ι → K) : Op ι K := ∑ i, u i • X i
def lower (u : ι → K) : Op ι K := ∑ i, u i • D i

theorem Dcreate (i : ι) (u : ι → K) :
    D i * create u = create u * D i + u i • (1 : Op ι K) := by
  simp only [create, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, DX, smul_add, sum_add_distrib]
  congr 1
  simp [smul_ite]

theorem lower_create (u v : ι → K) :
    lower u * create v = create v * lower u + (∑ i, u i * v i) • (1 : Op ι K) := by
  simp only [lower, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Dcreate,
    smul_add, sum_add_distrib, smul_smul, sum_smul]

def empty : State ι K := fun A => if A = ∅ then 1 else 0

omit [CharP K 2] in
theorem lower_empty (u : ι → K) : lower u empty = 0 := by
  ext A
  simp [lower, LinearMap.sum_apply, Finset.sum_apply, empty]

omit [CharP K 2] in
theorem Xcreate (i : ι) (v : ι → K) : X i * create v = create v * X i := by
  simp only [create, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  exact sum_congr rfl fun j _ => by rw [XX i j]

theorem lowerX (i : ι) (u : ι → K) :
    lower u * X i = X i * lower u + u i • (1 : Op ι K) := by
  simp only [lower, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, DX, smul_add, sum_add_distrib]
  congr 1
  simp [smul_ite]

omit [CharP K 2] in
theorem Jlower (u : ι → K) : J * lower u = create u * J := by
  simp [lower, create, mul_sum, sum_mul, JD]

omit [CharP K 2] in
theorem Jcreate (u : ι → K) : J * create u = lower u * J := by
  simp [lower, create, mul_sum, sum_mul, JX]

end DimerStrip.Parity
