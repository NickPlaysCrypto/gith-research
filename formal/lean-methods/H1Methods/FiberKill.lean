import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cancellation on each intermediate word separately, motivated by MO 265468. -/

namespace H1Methods.FiberKill

open Finset

variable {ι W L R : Type*} [Fintype ι] [Fintype L] [CommRing R]

/-- For distinct words of the same weight some coordinate must decrease. -/
theorem descent {a b : ι → ℕ} (h : ∑ i, a i = ∑ i, b i) (hne : a ≠ b) :
    ∃ i, b i < a i := by
  by_contra! hall
  have hex : ∃ i, a i ≠ b i := by
    by_contra! e
    exact hne (funext e)
  obtain ⟨j, hj⟩ := hex
  exact (sum_lt_sum (fun i _ => hall i)
    ⟨j, mem_univ j, lt_of_le_of_ne (hall j) hj⟩).ne h

variable [DecidableEq ι]

/-- A vanishing local contraction kills the sum over all intermediate labels. -/
theorem contraction (A B : ι → L → R) {j : ι}
    (hz : ∑ l, A j l * B j l = 0) :
    ∑ x : ι → L, (∏ i, A i (x i)) * (∏ i, B i (x i)) = 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => L) (fun i l => A i l * B i l)]
  exact prod_eq_zero (mem_univ j) hz

/-- W can be any selected collection, including a non-product subset. Each
retained word comes with the complete fiber of labels. -/
def lift (c : W → ι → ℕ) (K : ι → ℕ → ℕ → L → L → R) :
    Matrix (W × (ι → L)) (W × (ι → L)) R :=
  Matrix.of fun a b => ∏ i, K i (c a.1 i) (c b.1 i) (a.2 i) (b.2 i)

/-- With a local zero for every decreasing coordinate and intermediate
symbol, the restricted square vanishes between distinct equal-weight words. -/
theorem square [Fintype W] (c : W → ι → ℕ) (K : ι → ℕ → ℕ → L → L → R)
    (kill : ∀ i p q r x y, q < p → ∑ l, K i p r x l * K i r q l y = 0)
    {a b : W} (h : ∑ i, c a i = ∑ i, c b i) (hne : c a ≠ c b)
    (x y : ι → L) : (lift c K * lift c K) (a,x) (b,y) = 0 := by
  obtain ⟨j,hj⟩ := descent h hne
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_eq_zero fun w _ => ?_
  exact contraction (fun i l => K i (c a i) (c w i) (x i) l)
    (fun i l => K i (c w i) (c b i) l (y i)) (j := j) (kill _ _ _ _ _ _ hj)

end H1Methods.FiberKill
