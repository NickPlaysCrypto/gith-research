import Mathlib

/-!
# Independent differences force independence of a shifted tuple

For m ≥ 1, take m+1 tuples of length m over K inside L. If m² elements
obtained from these tuples are algebraically independent, some tuple
is independent. When independence is invariant by translation, the initial
tuple is independent. No analytic, differential, or Ax hypothesis is
needed for this finite implication.
-/

noncomputable section

namespace ShiftWindows

open AlgebraicIndependent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem loss {k : ℕ} (f : Fin (k+1) → L) (h : ¬ AlgebraicIndependent K f) :
    (matroid K L).eRk (Set.range f) ≤ (k : ℕ∞) := by
  by_contra! hlt
  have hmin := (ENat.add_one_le_iff (by simp : (k : ℕ∞) ≠ ⊤)).mpr hlt
  have hlo : (Set.univ : Set (Fin (k+1))).encard ≤ (matroid K L).eRk (Set.range f) := by
    simpa only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      Nat.cast_add_one] using hmin
  have hup := (matroid K L).eRk_le_encard (Set.range f)
  have hr := Set.encard_image_le f Set.univ
  rw [Set.image_univ] at hr
  have hinj : Function.Injective f := Set.injOn_univ.mp
    (Set.finite_univ.injOn_of_encard_image_eq (by
      rw [Set.image_univ]; exact le_antisymm hr (hlo.trans hup)))
  have hind := (Matroid.indep_iff_eRk_eq_encard_of_finite (M := matroid K L)
    (Set.finite_range f)).mpr (le_antisymm hup (hr.trans hlo))
  exact h ((algebraicIndependent_subtype_range hinj).mp (matroid_indep_iff.mp hind))

omit [Field L] in
theorem union_bound {ι : Type*} (P : Matroid L) (X : ι → Set L) (b : ℕ)
    (h : ∀ i, P.eRk (X i) ≤ (b : ℕ∞)) (s : Finset ι) :
    P.eRk (⋃ i ∈ s, X i) ≤ (↑s.card : ℕ∞) * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : (⋃ j ∈ insert i s, X j) = X i ∪ ⋃ j ∈ s, X j := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      aesop
    rw [he, Finset.card_insert_of_notMem hi,
      Nat.cast_add_one, add_mul, one_mul, add_comm]
    exact (P.eRk_union_le_eRk_add_eRk _ _).trans (add_le_add (h i) ih)

/-- Finite counting step. The entries recovered from all blocks may even be
algebraic over their joint coefficient algebra. -/
theorem some_block {m : ℕ} (hm : 0 < m) (Z : Fin (m+1) → Fin m → L)
    (Y : Fin m × Fin m → L) (hY : AlgebraicIndependent K Y)
    (hrec : ∀ j, IsAlgebraic (Algebra.adjoin K (⋃ i, Set.range (Z i))) (Y j)) :
    ∃ i, AlgebraicIndependent K (Z i) := by
  cases m with
  | zero => omega
  | succ k =>
    by_contra! hdep
    let S := ⋃ i, Set.range (Z i)
    let P := matroid K L
    have hsub : Set.range Y ⊆ P.closure S := by
      rw [show P = matroid K L from rfl, matroid_closure_eq]
      rintro _ ⟨j, rfl⟩
      exact (Subalgebra.mem_algebraicClosure _ _).mpr (hrec j)
    have hind : P.Indep (Set.range Y) := matroid_indep_iff.mpr hY.to_subtype_range
    have hlo := hY.injective.encard_range.trans
      (hind.eRk_eq_encard.symm.le.trans (P.eRk_mono hsub))
    rw [P.eRk_closure_eq, ENat.card_eq_coe_fintype_card,
      Fintype.card_prod, Fintype.card_fin] at hlo
    have hu := union_bound P (fun i => Set.range (Z i)) k
      (fun i => loss (Z i) (hdep i)) Finset.univ
    simp only [Finset.mem_univ, Set.iUnion_true, Finset.card_univ, Fintype.card_fin] at hu
    have hle := hlo.trans hu
    rw [← Nat.cast_mul] at hle
    have hnat := Nat.cast_le.mp hle
    nlinarith

/-- Blocks indexed by consecutive translations. Y is the tuple of finite
window sums recovered by subtracting a linear transform of the next block.
The matrix may depend on the window. -/
theorem shift_transfer {m : ℕ} (hm : 0 < m) (Z : Fin (m+1) → Fin m → L)
    (A : Fin m → Fin m → Fin m → K) (Y : Fin m × Fin m → L)
    (hY : AlgebraicIndependent K Y)
    (hwin : ∀ i j, Y (i,j) = Z i.castSucc j -
      ∑ k, algebraMap K L (A i j k) * Z i.succ k)
    (hshift : ∀ i, AlgebraicIndependent K (Z i) → AlgebraicIndependent K (Z 0)) :
    AlgebraicIndependent K (Z 0) := by
  let S := Algebra.adjoin K (⋃ i, Set.range (Z i))
  have hZ (i j) : Z i j ∈ S := Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i, j, rfl⟩)
  have hy (p : Fin m × Fin m) : Y p ∈ S := by
    rcases p with ⟨i, j⟩
    rw [hwin]
    exact S.sub_mem (hZ _ _) (S.sum_mem fun k _ => S.mul_mem (S.algebraMap_mem _) (hZ _ _))
  obtain ⟨i, hi⟩ := some_block hm Z Y hY
    (fun p => isAlgebraic_algebraMap (A := L) (⟨Y p, hy p⟩ : S))
  exact hshift i hi

end ShiftWindows
