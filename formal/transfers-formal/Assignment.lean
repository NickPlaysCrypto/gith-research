import Mathlib

/- Adaptation of mo-363072, credited to @carl2sheriff.
   https://github.com/lefttosolve2/open-math-agents/tree/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6
   statements/mo-363072.lean and proofs/mo-363072.lean (Apache-2.0, see NOTICE).
   Standalone statement as a proposition, named theorem and isolated namespace. -/
namespace LTS.Assignment

/-!
# Frobenius pairing with an optimal permutation

Lo Celso, MathOverflow question 363072, revised 15 June 2020.
Source: https://mathoverflow.net/questions/363072 (CC BY-SA 4.0).

A permutation set is the graph of a permutation. Ties in the maximum
assignment score and zero entries of either sign are allowed.
-/

namespace OMA.S_mo_363072

abbrev claim : Prop :=
    ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (hon : ∀ i, 0 ≤ A i (σ i)) (hoff : ∀ i j, j ≠ σ i → A i j ≤ 0)
    (hmax : ∀ τ : Equiv.Perm (Fin n), ∑ i, B i (τ i) ≤ ∑ i, B i (σ i)),
    0 ≤ ∑ i, ∑ j, A i j * B i j

end OMA.S_mo_363072


theorem nonnegative : OMA.S_mo_363072.claim := by
  classical
  intro n A B hrow hcol _ σ hon hoff hmax
  let m : ℝ := 1 + ∑ i, A i (σ i)
  have mp : 0 < m := by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hon k]
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => (if j = σ i then 1 else 0) - A i j / m
  have hS : S ∈ (doublyStochastic ℝ (Fin n) : Set _) := mem_doublyStochastic_iff_sum.2
    ⟨fun i j => by
      by_cases h : j = σ i
      · subst h; simp only [S, ite_true, sub_nonneg]
        exact (div_le_one mp).2 (by linarith [Finset.single_le_sum (f := fun k => A k (σ k)) (fun k _ => hon k) (Finset.mem_univ i)])
      · simp only [S, h, ite_false]; linarith [div_nonpos_of_nonpos_of_nonneg (hoff i j h) mp.le],
     fun i => by simp [S, Finset.sum_sub_distrib, ← Finset.sum_div, hrow i],
     fun j => by simp [S, Finset.sum_sub_distrib, ← Finset.sum_div, hcol j, ← σ.symm_apply_eq]⟩
  rw [doublyStochastic_eq_convexHull_permMatrix] at hS
  have hle : S ∈ {M : Matrix (Fin n) (Fin n) ℝ | ∑ i, ∑ j, M i j * B i j ≤ ∑ i, B i (σ i)} := convexHull_min
    (by rintro _ ⟨τ, rfl⟩; simpa [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, ite_mul] using hmax τ)
    (convex_halfSpace_le ⟨fun _ _ => by simp [add_mul, Finset.sum_add_distrib], fun _ _ => by simp [mul_assoc, Finset.mul_sum]⟩ _) hS
  have he : ∑ i, ∑ j, S i j * B i j = ∑ i, B i (σ i) - (∑ i, ∑ j, A i j * B i j) / m := by
    simp [S, sub_mul, Finset.sum_sub_distrib, ite_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  dsimp at hle
  linarith [(le_div_iff₀ mp).1 (show 0 ≤ (∑ i, ∑ j, A i j * B i j) / m by linarith)]

end LTS.Assignment
