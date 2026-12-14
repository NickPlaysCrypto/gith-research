import DimerTransfer.Sections

/-! Nonzero denominators follow from explicit all-longitudinal paths. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer
variable {ι : Type*} [Fintype ι]

lemma empty_fill (mono : ι → ℝ) (edge : ι → ι → ℝ) : fillings mono edge ∅ = 1 := by
  unfold fillings
  rw [sum_eq_single id]
  · simp
  · intro f _ h
    rw [if_neg]
    exact fun hf => h (funext fun i => (hf i).2 (notMem_empty i))
  · exact fun h => False.elim (h (mem_univ _))

lemma orbit_nonneg {K : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (n : ℕ) (i : ι) : 0 ≤ orbit K v n i := by
  induction n generalizing i with
  | zero => exact hv i
  | succ n ih => exact sum_nonneg fun j _ => mul_nonneg (hk i j) (ih j)

lemma one_step_pos {K : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {i j : ι}
    (hij : 0 < K i j) (hj : 0 < v j) : 0 < op K v i :=
  sum_pos' (fun k _ => mul_nonneg (hk i k) (hv k)) ⟨j, mem_univ _, mul_pos hij hj⟩

omit [Fintype ι] in
lemma basis_nonneg (i j : ι) : 0 ≤ basisVec i j := by
  unfold basisVec
  split <;> simp

theorem periodic_nonneg {K : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ K i j) (n : ℕ) :
    0 ≤ periodic K n := sum_nonneg fun i _ => orbit_nonneg hk (basis_nonneg i) n i

theorem cycle_pos {K : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ K i j) {i j : ι}
    (hij : 0 < K i j) (hji : 0 < K j i) (n : ℕ) : 0 < periodic K (2*n) := by
  have h (m : ℕ) : 0 < orbit K (basisVec i) (2*m) i := by
    induction m with
    | zero => simp [orbit, basisVec]
    | succ m ih =>
      rw [show 2*m.succ = 2*m+1+1 by omega, orbit]
      exact one_step_pos hk (orbit_nonneg hk (basis_nonneg i) (2*m+1)) hij
        (one_step_pos hk (orbit_nonneg hk (basis_nonneg i) (2*m)) hji ih)
  exact sum_pos' (fun k _ => orbit_nonneg hk (basis_nonneg k) _ _)
    ⟨i, mem_univ _, h n⟩

theorem six_pos (n : ℕ) : 0 < periodic six (2*n) := by
  apply cycle_pos six_nonneg (i := ∅) (j := univ)
  · simpa [six, sectionM, empty_fill] using sectionD_pos ({0,5} : Finset (Fin 6)) univ
  · simpa [six, sectionM, empty_fill] using sectionD_pos ({0,5} : Finset (Fin 6)) ∅

theorem first_pos (L : ℕ) : 0 < Z L 2 := by
  have hk (i j) : 0 ≤ planeK L i j := by
    unfold planeK slice
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (fillings_nonneg (fun _ => le_rfl) _ _)
    · exact le_rfl
  have hv (i) : 0 ≤ firstVec L i := fillings_nonneg (fun _ => by norm_num [aCut]) _ _
  have ht : 0 < orbit (planeK L) (firstVec L) 1 univ := by
    apply one_step_pos hk hv (j := ∅)
    · simp [planeK, slice, Finset.sdiff_self, empty_fill]
    · simp [firstVec, empty_fill]
  have g := orbit_gram (K := planeK L) (slice_symm _ _) (firstVec L) 1 1
  unfold Z
  rw [← show dot (orbit (planeK L) (firstVec L) 1) (orbit (planeK L) (firstVec L) 1) =
    moment (planeK L) (firstVec L) 2 from g, dot_self]
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨univ, mem_univ _, pow_pos ht 2⟩

end DimerTransfer
