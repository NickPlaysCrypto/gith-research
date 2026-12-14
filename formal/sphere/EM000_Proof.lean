import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# EM-000 (Formal Proof): Abstract Classical Amplitude-Scaling No-Go Theorem

**Claim Class:** `ABSTRACT_NO_GO_OBSTRUCTION` (abstract real-vector-space / scalar-action level).
**Program:** `em-geometry-poincare-sphere` (PROPOSAL.md Section 5.1–5.4).

Complete Lean 4 proof matching `EM000_Statement.lean` with zero `sorry`s and standard axioms only.
-/

namespace PhysicsLab.EMGeometry.EM000

/-- Core EM-000 obstruction (PROPOSAL.md §5.1–5.2): if an admissible set `S` is closed under
real scalar multiplication, `U` is homogeneous of degree two, and there exists an admissible
witness `F₀ ∈ S` with strictly positive energy `U F₀ > 0`, then every target energy `u > 0`
is realized by a positive scalar multiple `a • F₀ ∈ S`. -/
theorem em000_abstract_energy_surjective
    {V : Type*} [SMul ℝ V]
    (S : Set V)
    (hS_scale : ∀ (a : ℝ) {F : V}, F ∈ S → a • F ∈ S)
    (U : V → ℝ)
    (hU_quad : ∀ (a : ℝ) (F : V), U (a • F) = a ^ 2 * U F)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < U F₀)
    {u : ℝ} (hu_pos : 0 < u) :
    ∃ a : ℝ, 0 < a ∧ a • F₀ ∈ S ∧ U (a • F₀) = u := by
  have hdiv_pos : 0 < u / U F₀ := div_pos hu_pos hF₀_pos
  refine ⟨Real.sqrt (u / U F₀), Real.sqrt_pos.mpr hdiv_pos, hS_scale _ hF₀_mem, ?_⟩
  rw [hU_quad, Real.sq_sqrt (le_of_lt hdiv_pos), div_mul_cancel₀ u (ne_of_gt hF₀_pos)]

/-- Under the EM-000 hypotheses, the set of strictly positive energies realized by admissible
solutions equals the entire positive real ray `(0, ∞)`. -/
theorem em000_abstract_realized_positive_energies_eq_Ioi
    {V : Type*} [SMul ℝ V]
    (S : Set V)
    (hS_scale : ∀ (a : ℝ) {F : V}, F ∈ S → a • F ∈ S)
    (U : V → ℝ)
    (hU_quad : ∀ (a : ℝ) (F : V), U (a • F) = a ^ 2 * U F)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < U F₀) :
    {u : ℝ | 0 < u ∧ ∃ F ∈ S, U F = u} = Set.Ioi (0 : ℝ) := by
  ext u
  constructor
  · rintro ⟨hu_pos, -⟩
    exact hu_pos
  · intro hu_pos
    rcases em000_abstract_energy_surjective S hS_scale U hU_quad hF₀_mem hF₀_pos hu_pos with
      ⟨a, -, ha_mem, ha_energy⟩
    exact ⟨hu_pos, a • F₀, ha_mem, ha_energy⟩

/-- No subset `D ⊆ ℝ` that omits even a single positive real energy `u > 0` can contain the
energies of all admissible positive-energy solutions. -/
theorem em000_abstract_no_proper_positive_spectrum
    {V : Type*} [SMul ℝ V]
    (S : Set V)
    (hS_scale : ∀ (a : ℝ) {F : V}, F ∈ S → a • F ∈ S)
    (U : V → ℝ)
    (hU_quad : ∀ (a : ℝ) (F : V), U (a • F) = a ^ 2 * U F)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < U F₀)
    (D : Set ℝ) (hmiss : ∃ u : ℝ, 0 < u ∧ u ∉ D) :
    ¬ (∀ F ∈ S, 0 < U F → U F ∈ D) := by
  intro hsub
  rcases hmiss with ⟨u, hu_pos, hu_not_mem⟩
  rcases em000_abstract_energy_surjective S hS_scale U hU_quad hF₀_mem hF₀_pos hu_pos with
    ⟨a, -, ha_mem, ha_energy⟩
  have hmem : U (a • F₀) ∈ D := hsub (a • F₀) ha_mem (ha_energy.symm ▸ hu_pos)
  exact hu_not_mem (ha_energy ▸ hmem)

private lemma not_countable_Ioi_zero : ¬ (Set.Ioi (0 : ℝ)).Countable := by
  intro hIoi
  have hle : Cardinal.mk (Set.Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hIoi.to_subtype
  rw [Cardinal.mk_Ioi_real] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- No countable energy set `D ⊆ ℝ` can contain all admissible positive energies. -/
theorem em000_abstract_no_countable_quantization
    {V : Type*} [SMul ℝ V]
    (S : Set V)
    (hS_scale : ∀ (a : ℝ) {F : V}, F ∈ S → a • F ∈ S)
    (U : V → ℝ)
    (hU_quad : ∀ (a : ℝ) (F : V), U (a • F) = a ^ 2 * U F)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < U F₀)
    (D : Set ℝ) (hD_countable : D.Countable) :
    ∃ F ∈ S, 0 < U F ∧ U F ∉ D := by
  have hnot_sub : ¬ (Set.Ioi (0 : ℝ) ⊆ D) := by
    intro hsub
    exact not_countable_Ioi_zero (hD_countable.mono hsub)
  rcases Set.not_subset.mp hnot_sub with ⟨u, hu_pos, hu_not_mem⟩
  rcases em000_abstract_energy_surjective S hS_scale U hU_quad hF₀_mem hF₀_pos hu_pos with
    ⟨a, -, ha_mem, ha_energy⟩
  exact ⟨a • F₀, ha_mem, ha_energy.symm ▸ hu_pos, ha_energy.symm ▸ hu_not_mem⟩

/-- Corollary for any `ℕ`-indexed candidate energy sequence `E : ℕ → ℝ` (including candidate
mass/energy formulas such as `E_n = (120 m_e c² / (α π²)) · n/(n-1)` on any countable index
domain): there always exists an admissible positive-energy field whose energy avoids the
entire sequence. -/
theorem em000_abstract_no_sequence_quantization
    {V : Type*} [SMul ℝ V]
    (S : Set V)
    (hS_scale : ∀ (a : ℝ) {F : V}, F ∈ S → a • F ∈ S)
    (U : V → ℝ)
    (hU_quad : ∀ (a : ℝ) (F : V), U (a • F) = a ^ 2 * U F)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < U F₀)
    (E : ℕ → ℝ) :
    ∃ F ∈ S, 0 < U F ∧ ∀ n : ℕ, U F ≠ E n := by
  rcases em000_abstract_no_countable_quantization S hS_scale U hU_quad hF₀_mem hF₀_pos
      (Set.range E) (Set.countable_range E) with ⟨F, hF_mem, hF_pos, hF_not_mem⟩
  refine ⟨F, hF_mem, hF_pos, ?_⟩
  intro n hEq
  exact hF_not_mem ⟨n, hEq.symm⟩

private lemma bilinear_diag_quadratic
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : ℝ) (F : V) :
    B (a • F) (a • F) = a ^ 2 * B F F := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc]

/-- Bridge-ready real vector space specialization: for any real linear subspace `S` (modeling
homogeneous linear Maxwell equations and boundary conditions) and bilinear energy form `B`
(modeling `U(E,B) = (1/2) ∫ (ε₀ |E|² + |B|² / μ₀) dV`), a single positive-energy witness
`F₀ ∈ S` yields a nonzero admissible solution at every positive total energy `u > 0`. -/
theorem em000_abstract_linear_quadratic_obstruction
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {F₀ : V} (hF₀_mem : F₀ ∈ S) (hF₀_pos : 0 < B F₀ F₀)
    {u : ℝ} (hu_pos : 0 < u) :
    ∃ F ∈ S, F ≠ 0 ∧ B F F = u := by
  have hF₀_ne : F₀ ≠ 0 := by
    intro hzero
    subst hzero
    simp at hF₀_pos
  rcases em000_abstract_energy_surjective
      (S : Set V)
      (fun a _ hF => S.smul_mem a hF)
      (fun F => B F F)
      (bilinear_diag_quadratic B)
      hF₀_mem hF₀_pos hu_pos with ⟨a, ha_pos, ha_mem, ha_energy⟩
  exact ⟨a • F₀, ha_mem, smul_ne_zero (ne_of_gt ha_pos) hF₀_ne, ha_energy⟩

/-- Mode-frequency invariance obstruction (PROPOSAL.md §5.2 & §6): discrete spatial curl
eigenfrequencies (`curlOp F = lam • F`, `divOp F = 0`) do NOT force discrete classical total
energies. Rescaling `F₀` preserves the exact eigenvalue `lam`, divergence-free condition,
subspace membership, and nonzeroness while attaining every positive total energy `u > 0`. -/
theorem em000_abstract_eigenmode_amplitude_obstruction
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Submodule ℝ V)
    (curlOp : V →ₗ[ℝ] V)
    (divOp : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {lam : ℝ} {F₀ : V}
    (hF₀_mem : F₀ ∈ S)
    (hF₀_curl : curlOp F₀ = lam • F₀)
    (hF₀_div : divOp F₀ = 0)
    (hF₀_pos : 0 < B F₀ F₀)
    {u : ℝ} (hu_pos : 0 < u) :
    ∃ F ∈ S, F ≠ 0 ∧ curlOp F = lam • F ∧ divOp F = 0 ∧ B F F = u := by
  have hF₀_ne : F₀ ≠ 0 := by
    intro hzero
    subst hzero
    simp at hF₀_pos
  rcases em000_abstract_energy_surjective
      (S : Set V)
      (fun a _ hF => S.smul_mem a hF)
      (fun F => B F F)
      (bilinear_diag_quadratic B)
      hF₀_mem hF₀_pos hu_pos with ⟨a, ha_pos, ha_mem, ha_energy⟩
  refine ⟨a • F₀, ha_mem, smul_ne_zero (ne_of_gt ha_pos) hF₀_ne, ?_, ?_, ha_energy⟩
  · rw [map_smul, hF₀_curl, smul_comm]
  · rw [map_smul, hF₀_div, smul_zero]

end PhysicsLab.EMGeometry.EM000
