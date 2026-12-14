import Invariant.Core
import Invariant.Transport
import Invariant.Geometry

namespace Invariant

theorem A1_constant_example : ∃ c : Certificate (fun _ : Bool => True) (fun _ : Bool => True),
    ¬ Function.Injective c.forward := by
  refine ⟨⟨fun _ => false,fun _ => false,fun _ _ => trivial,fun _ _ => trivial⟩,?_⟩
  intro inj
  exact Bool.noConfusion (@inj true false rfl)

/-- Two partitions of the same five labels define the star and the square with an isolated vertex. -/
def starAdj (i j : Fin 5) : Prop := (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)
def squareAdj (i j : Fin 5) : Prop :=
  (i < 2 ∧ 2 ≤ j ∧ j < 4) ∨ (j < 2 ∧ 2 ≤ i ∧ i < 4)

instance (i j : Fin 5) : Decidable (starAdj i j) := by unfold starAdj; infer_instance
instance (i j : Fin 5) : Decidable (squareAdj i j) := by unfold squareAdj; infer_instance

def adjacency (r : Fin 5 → Fin 5 → Prop) [DecidableRel r] : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i j => if r i j then 1 else 0

theorem E3_simple_graphs : (∀ i j, starAdj i j ↔ starAdj j i) ∧ (∀ i, ¬starAdj i i) ∧
    (∀ i j, squareAdj i j ↔ squareAdj j i) ∧ (∀ i, ¬squareAdj i i) := by decide

theorem E3_no_iso : ¬ ∃ e : Fin 5 ≃ Fin 5, ∀ i j, starAdj i j ↔ squareAdj (e i) (e j) := by
  rintro ⟨e,he⟩
  have all : ∀ i, ∃ j, starAdj i j := by decide
  obtain ⟨j,hj⟩ := all (e.symm 4)
  have h := (he _ _).mp hj
  rw [e.apply_symm_apply] at h
  exact (show ∀ j, ¬ squareAdj 4 j by decide) _ h

/-- The two adjacency matrices factor in opposite orders over the rationals. -/
theorem E3_cospectral : (adjacency starAdj).charpoly = (adjacency squareAdj).charpoly := by
  let U : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
    if i = 0 then (if j < 2 then 1 else 0) else (if 2 ≤ j ∧ j < 4 then 1/2 else 0)
  let V : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
    if i < 2 then (if j ≠ 0 then 1/2 else 0) else (if i < 4 ∧ j = 0 then 1 else 0)
  have star : U * V = adjacency starAdj := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ,U,V,adjacency,starAdj,Fin.lt_def,Fin.le_def]
  have square : V * U = adjacency squareAdj := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ,U,V,adjacency,starAdj,squareAdj,Fin.lt_def,Fin.le_def] <;> decide
  rw [← star, ← square, Matrix.charpoly_mul_comm]

theorem D3_nontrivial_example :
    ∃ p : Chain Bool (fun _ => (0 : ℕ)) Bool (fun _ => 0), p.equiv ≠ Equiv.refl Bool := by
  let p : Chain Bool (fun _ => (0 : ℕ)) Bool (fun _ => 0) :=
    .snoc .nil (Equiv.swap true false) (fun _ => rfl)
  refine ⟨p,D3_moved p true ?_⟩
  simp [p, Chain.equiv]

end Invariant
