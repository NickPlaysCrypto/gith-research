import DimerParity.Operators

/-!
An edge of the column acts by 1 + Xᵢ Xⱼ. Compose this action for all possible
edges. The occupancy equations kill overlapping edges, and conjugation sends
lowering to lowering plus creation by the graph adjacency operator.
-/
open Finset
open scoped Classical
noncomputable section
namespace DimerStrip.Parity
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]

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

end DimerStrip.Parity
