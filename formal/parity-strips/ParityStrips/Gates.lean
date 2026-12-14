import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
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
namespace ParityStrips

abbrev State (ι K : Type) := Finset ι → K
abbrev Op (ι K : Type) [CommRing K] := Module.End K (State ι K)

variable {ι K : Type} [CommRing K] [DecidableEq ι]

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

/-!
An edge of the column acts by 1 + Xᵢ Xⱼ. Compose this action for all possible
edges. The occupancy equations kill overlapping edges, and conjugation sends
lowering to lowering plus creation by the graph adjacency operator.
-/
end ParityStrips
namespace ParityStrips
variable {ι K : Type} [CommRing K] [DecidableEq ι] [Fintype ι]

def occ (A : Finset ι) (i : ι) : ℤ := if i ∈ A then 1 else 0

def δ (i : ι) (j : ι) : ℤ := if j = i then 1 else 0

def stamp (f : ι → ℤ) : Op ι K where
  toFun v A := ∑ B : Finset ι, if occ B + f = occ A then v B else 0
  map_add' x y := by funext A; simp [ite_add_zero, ← sum_add_distrib]
  map_smul' c x := by
    funext A
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl; intros; split <;> simp

theorem stamp_zero : (stamp 0 : Op ι K) = 1 := by
  have he (A B : Finset ι) : occ B = occ A ↔ B = A := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    ext i
    have := congrFun h i
    simp only [occ] at this
    split_ifs at this <;> simp_all
  apply LinearMap.ext; intro v; funext A
  change (∑ B : Finset ι, if occ B + 0 = occ A then v B else 0) = v A
  simp [he]

theorem stamp_inc (f : ι → ℤ) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    (stamp (δ i + f) : Op ι K) = X i * stamp f := by
  apply LinearMap.ext; intro v; funext A
  rw [Module.End.mul_apply, X_apply]
  by_cases ha : i ∈ A
  · rw [if_pos ha]
    have eq : occ A = δ i + occ (A.erase i) := by
      ext j
      by_cases h : j = i <;> simp [occ, δ, h, ha]
    change (∑ B, if occ B + (δ i + f) = occ A then v B else 0) = _
    apply sum_congr rfl
    intro B _
    rw [eq, add_left_comm]; simp
  rw [if_neg ha]
  apply sum_eq_zero
  intro B _
  apply if_neg
  intro h
  have := congrFun h i
  have := hf i
  simp [occ, δ, ha] at *
  split_ifs at * <;> omega

structure Wire (ι : Type) where
  src : ι
  dst : ι

def Wire.hit (e : Wire ι) : ι → ℤ := δ e.src + δ e.dst

def Wire.act (e : Wire ι) (u : ι → K) : ι → K :=
  fun x => (if x = e.src then u e.dst else 0) + (if x = e.dst then u e.src else 0)

def gate (e : Wire ι) : Op ι K := 1 + X e.src * X e.dst

variable {E : Type} [DecidableEq E]
def fill (l : E → Wire ι) (s : Finset E) : Op ι K :=
  ∑ t ∈ s.powerset, stamp (∑ e ∈ t, (l e).hit)

theorem step_fill (l : E → Wire ι) (s : Finset E) (a : E) (ha : a ∉ s) :
    (fill l (insert a s) : Op ι K) = gate (l a) * fill l s := by
  rw [fill, sum_powerset_insert ha, gate, add_mul, one_mul, fill, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hn (i : ι) : 0 ≤ (∑ e ∈ t, (l e).hit) i := by
    rw [Finset.sum_apply]
    apply sum_nonneg
    intro e _
    simp [Wire.hit, δ]
    split_ifs <;> omega
  rw [sum_insert (fun h => ha (mem_powerset.mp ht h)), Wire.hit, add_assoc, stamp_inc _ _,
    stamp_inc _ hn, mul_assoc]
  intro i
  simp only [Pi.add_apply]
  exact add_nonneg (by unfold δ; split <;> norm_num) (hn i)

theorem create_add (u v : ι → K) : create (u+v) = create u + create v := by
  simp [create, add_smul, sum_add_distrib]

theorem wire_create (l : Wire ι) (u : ι → K) :
    create (l.act u) = u l.dst • X l.src + u l.src • X l.dst := by
  simp [create, Wire.act, add_smul, sum_add_distrib, ite_smul]

theorem gate_comm (l : Wire ι) (u : ι → K) : gate l * create u = create u * gate l := by
  rw [gate, add_mul, mul_add, one_mul, mul_one, mul_assoc, Xcreate, ← mul_assoc, Xcreate, mul_assoc]

omit [Fintype ι] in
theorem kill_left (i j : ι) : (X i : Op ι K) * X j * X i = 0 := by
  rw [mul_assoc, XX j i, ← mul_assoc, Xsq, zero_mul]

omit [Fintype ι] in
theorem kill_right (i j : ι) : (X i : Op ι K) * X j * X j = 0 := by
  rw [mul_assoc, Xsq, mul_zero]

variable [CharP K 2]
omit [Fintype ι] in
theorem gate_sq (l : Wire ι) : (gate l : Op ι K) * gate l = 1 := by
  rw [gate, add_mul, one_mul, mul_add, mul_one, ← mul_assoc, kill_left, zero_mul,
    add_zero, add_assoc]
  have h (P : Op ι K) : P + P = 0 := by
    apply LinearMap.ext; intro v; funext A
    exact CharTwo.add_self_eq_zero _
  rw [h, add_zero]

theorem gate_lower (l : Wire ι) (u : ι → K) :
    lower u * gate l = gate l * (lower u + create (l.act u)) := by
  rw [wire_create, gate, mul_add, mul_one, ← mul_assoc, lowerX, add_mul,
    mul_assoc, lowerX, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  simp only [add_mul, mul_add, one_mul, mul_smul_comm, kill_left, kill_right,
    add_zero]
  simp only [mul_assoc]
  abel

theorem fill_properties (l : E → Wire ι) (s : Finset E) (u : ι → K) :
    Function.Injective (fill l s : Op ι K) ∧
    create u * fill l s = fill l s * create u ∧
    lower u * fill l s = fill l s * (lower u + create (∑ e ∈ s, (l e).act u)) := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simp [fill, stamp_zero, create]
    exact Function.injective_id
  | @insert e s he ih =>
    rw [step_fill _ _ _ he, sum_insert he, create_add]
    refine ⟨?_,?_,?_⟩
    · intro x y h
      have eq := congrArg (gate (l e) : Op ι K) h
      change ((gate (l e) * gate (l e)) * fill l s : Op ι K) x =
        ((gate (l e) * gate (l e)) * fill l s : Op ι K) y at eq
      rw [gate_sq, one_mul] at eq
      exact (ih u).1 eq
    · rw [← mul_assoc, ← gate_comm, mul_assoc, (ih u).2.1, mul_assoc]
    · rw [← mul_assoc, gate_lower, mul_assoc, add_mul, (ih u).2.2, (ih _).2.1]
      simp only [mul_add, mul_assoc]
      abel

end ParityStrips
