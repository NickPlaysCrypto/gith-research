import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A directional marker and the two energy estimates behind MO 158834. -/

namespace H1Methods.Crossings

open Finset

variable {ι J : Type*}

/-- Decrementing a zero in a binary word creates a unique 2. The result
identifies both the changed coordinate and the entire original word. -/
theorem decode [DecidableEq ι] (x y : ι → ZMod 3)
    (hy : ∀ k, y k ≠ 2) (i j : ι) (hx : x i = 0)
    (e : ∀ k, x k - (if k = i then 1 else 0) = y k - (if k = j then 1 else 0)) :
    i = j ∧ x = y := by
  have hij : i = j := by
    by_contra h
    apply hy i
    have he := e i
    rw [hx, if_pos rfl, if_neg h, sub_zero] at he
    exact he.symm.trans (by decide)
  subst j
  exact ⟨rfl, funext fun k => sub_left_inj.mp (e k)⟩

/-- No column contributes twice, so one pays the maximum row size just once. -/
theorem disjoint_energy [DecidableEq J] (rows : Finset ι) (cols : Finset J)
    (N : ι → Finset J) (d : ℕ) (hsize : ∀ i ∈ rows, (N i).card ≤ d)
    (hdis : (rows : Set ι).PairwiseDisjoint N) (hsub : ∀ i ∈ rows, N i ⊆ cols)
    (v : J → ℝ) :
    ∑ i ∈ rows, (∑ j ∈ N i, v j) ^ 2 ≤ d * ∑ j ∈ cols, v j ^ 2 := by
  calc
    _ ≤ ∑ i ∈ rows, (d : ℝ) * ∑ j ∈ N i, v j ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      have h := sum_mul_sq_le_sq_mul_sq (N i) (fun _ => (1 : ℝ)) v
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize i hi)
        (sum_nonneg fun j _ => sq_nonneg (v j)))
    _ = d * ∑ j ∈ rows.biUnion N, v j ^ 2 := by rw [sum_biUnion hdis, mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
        (fun j _ _ => sq_nonneg (v j))) (Nat.cast_nonneg _)
      intro j hj
      obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hj
      exact hsub i hi hj

/-- On equally large layers the constant test vector witnesses coherent gain. -/
theorem coherent_energy (rows : Finset ι) (cols : Finset J) (N : ι → Finset J)
    (r : ℕ) (heq : rows.card = cols.card) (h : ∀ i ∈ rows, (N i).card = r) :
    ∑ i ∈ rows, (∑ _j ∈ N i, (1 : ℝ)) ^ 2 = (cols.card : ℝ) * r ^ 2 := by
  calc
    _ = ∑ _i ∈ rows, (r : ℝ) ^ 2 := sum_congr rfl fun i hi => by simp [h i hi]
    _ = _ := by simp [heq]

end H1Methods.Crossings
