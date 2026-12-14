import ParityStrips.Gates

/-! Select monomer sites with their weights, rejecting repeated occupancies. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips
variable {ι R : Type} [CommRing R] [DecidableEq ι] [Fintype ι]

def singles (a : ι → R) (s : Finset ι) : Op ι R :=
  ∑ t ∈ s.powerset, (∏ i ∈ t, a i) • stamp (∑ i ∈ t, δ i)

def chooseSite (a : ι → R) (i : ι) : Op ι R := 1 + a i • X i

theorem singles_step (a : ι → R) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    singles a (insert i s) = chooseSite a i * singles a s := by
  rw [singles, sum_powerset_insert hi, chooseSite, add_mul, one_mul, singles, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  rw [prod_insert hit, sum_insert hit, stamp_inc, smul_mul_assoc, mul_smul_comm, mul_smul]
  intro j
  rw [Finset.sum_apply]
  exact sum_nonneg (fun _ _ => by unfold δ; split <;> norm_num)

theorem site_create (a : ι → R) (i : ι) (u : ι → R) :
    create u * chooseSite a i = chooseSite a i * create u := by
  rw [chooseSite, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, Xcreate]

theorem singles_create (a : ι → R) (s : Finset ι) (u : ι → R) :
    create u * singles a s = singles a s * create u := by
  induction s using Finset.induction_on with
  | empty => simp [singles, stamp_zero]
  | @insert i s hi ih =>
    rw [singles_step _ _ _ hi, ← mul_assoc, site_create, mul_assoc, ih, mul_assoc]

theorem singles_X (a : ι → R) (s : Finset ι) (i : ι) :
    X i * singles a s = singles a s * X i := by
  simpa [create,ite_smul] using singles_create a s (fun j => if j = i then 1 else 0)

def shiftOp (a u : ι → R) (s : Finset ι) : Op ι R :=
  ∑ i ∈ s, (a i * u i) • (1 + X i : Op ι R)

theorem shift_full (a u : ι → R) :
    shiftOp a u univ = (∑ i, a i * u i) • (1 : Op ι R) + create (a*u) := by
  simp [shiftOp, smul_add, sum_add_distrib, sum_smul, create]

variable [CharP R 2] (a : ι → R) (ha : ∀ i, a i = 0 ∨ a i = 1)

omit [Fintype ι] in
theorem site_sq (i : ι) : chooseSite a i * chooseSite a i = 1 := by
  rw [chooseSite, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, Xsq,
    smul_zero, smul_zero, add_zero, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

include ha in
theorem site_lower (i : ι) (u : ι → R) :
    lower u * chooseSite a i =
    chooseSite a i * (lower u + (a i * u i) • (1 + X i : Op ι R)) := by
  rcases ha i with h|h
  · simp [chooseSite,h]
  have hsq : (1 + X i : Op ι R)*(1+X i) = 1 := by
    simpa [chooseSite,h] using site_sq a i
  rw [chooseSite,h,one_smul,one_mul,mul_add (1 + X i), mul_smul_comm, hsq,
    mul_add, mul_one, lowerX, add_mul, one_mul, add_assoc]

include ha in
theorem singles_properties (s : Finset ι) (u : ι → R) :
    Function.Injective (singles a s) ∧
    lower u * singles a s = singles a s * (lower u + shiftOp a u s) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [singles, stamp_zero, shiftOp]
    exact Function.injective_id
  | @insert i s hi ih =>
    rw [singles_step _ _ _ hi]
    constructor
    · intro x y h
      have e := congrArg (chooseSite a i) h
      change ((chooseSite a i * chooseSite a i) * singles a s) x =
        ((chooseSite a i * chooseSite a i) * singles a s) y at e
      rw [site_sq, one_mul] at e
      exact ih.1 e
    rw [← mul_assoc, site_lower a ha, mul_assoc, add_mul, ih.2, smul_mul_assoc,
      add_mul, one_mul, singles_X]
    unfold shiftOp
    rw [sum_insert hi, mul_assoc, mul_add (singles a s), mul_add (singles a s),
      mul_add (singles a s), mul_smul_comm, mul_add (singles a s), mul_one]
    congr 1
    abel

end ParityStrips
