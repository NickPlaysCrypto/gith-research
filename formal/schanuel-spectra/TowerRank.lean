import MovingPole

/-!
# Locate a rank-two equation along a finite sequence

V i records the rational span of exponent classes available after i
essential steps. The numerical input on V is the dimension bound from
differential Ax. Its analytic justification is separate. We derive the
first crossing and nonzero Jacobian minor, without postulating the index,
affine relation, multiplicities, or any limitation on polynomial degrees.
-/

noncomputable section

namespace TowerRank

open Polynomial Module Directional MovingPole

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem dimension_lower (V : ℕ → Submodule ℚ M)
    [∀ i, FiniteDimensional ℚ (V i)] {n : ℕ}
    (hs : ∀ i < n, V i < V (i+1)) : n ≤ finrank ℚ (V n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih (fun i hi => hs i (by omega)))
      (Submodule.finrank_lt_finrank_of_lt (hs n n.lt_succ_self)))

theorem crossing (V : ℕ → Submodule ℚ M)
    [∀ i, FiniteDimensional ℚ (V i)] (y : M) (W : ℕ → M) {n : ℕ}
    (h0 : y ∉ V 0) (hend : y ∈ V n)
    (hstep : ∀ i < n, V i ≤ V (i+1) ∧ W i ∈ V (i+1) ∧ W i ∉ V i)
    (hAx : ∀ i ≤ n, finrank ℚ (V i) ≤ i) :
    ∃ i < n, y ∉ V i ∧ ∃ r : ℚ, r ≠ 0 ∧ W i - r • y ∈ V i := by
  induction n with
  | zero => exact (h0 hend).elim
  | succ n ih =>
    by_cases hy : y ∈ V n
    · obtain ⟨i, hi, he⟩ := ih hy (fun i h => hstep i (by omega))
        (fun i h => hAx i (by omega))
      exact ⟨i, by omega, he⟩
    obtain ⟨hle, hw, hn⟩ := hstep n n.lt_succ_self
    have hlow := dimension_lower V (n := n) (fun i hi => by
      obtain ⟨hl, hm, hh⟩ := hstep i (by omega)
      exact lt_of_le_not_ge hl fun h => hh (h hm))
    have hsub : V n ⊔ ℚ ∙ y ≤ V (n+1) :=
      sup_le hle ((Submodule.span_singleton_le_iff_mem y _).mpr hend)
    have hgt : V n < V n ⊔ ℚ ∙ y :=
      lt_of_le_not_ge le_sup_left fun h =>
        hy (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
    have hdim := Submodule.finrank_lt_finrank_of_lt hgt
    have heq := Submodule.eq_of_le_of_finrank_le hsub
      ((hAx _ le_rfl).trans (Nat.succ_le_of_lt (lt_of_le_of_lt hlow hdim)))
    rw [← heq] at hw
    obtain ⟨b, hb, t, ht, he⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ht
    refine ⟨n, n.lt_succ_self, hy, r, ?_, ?_⟩
    · intro h
      rw [h, zero_smul, add_zero] at he
      exact hn (he ▸ hb)
    · rwa [← he, add_sub_cancel_right]

variable {L : Type*} [Field L] [CharZero L]

theorem locate (φ : L →ₗ[ℚ] M) (V : ℕ → Submodule ℚ M)
    [∀ i, FiniteDimensional ℚ (V i)] (F : ℕ → Subfield L)
    (x : L) (w : ℕ → L) {n : ℕ}
    (h0 : φ x ∉ V 0) (hend : φ x ∈ V n)
    (hstep : ∀ i < n, V i ≤ V (i+1) ∧ φ (w i) ∈ V (i+1) ∧ φ (w i) ∉ V i)
    (hAx : ∀ i ≤ n, finrank ℚ (V i) ≤ i)
    (hprior : ∀ i < n, ∀ b, φ b ∈ V i → b ∈ F i)
    (htarget : ∀ i < n, IsAlgebraic (F i) x → φ x ∈ V i) :
    ∃ i < n, Transcendental (F i) x ∧ ∃ (r : ℚ) (c : F i), r ≠ 0 ∧
      w i = algebraMap (F i) L (r : F i) * (x + algebraMap (F i) L c) := by
  obtain ⟨i, hi, hx, r, hr, hb⟩ := crossing V (φ x) (φ ∘ w) h0 hend hstep hAx
  have hm : φ (r⁻¹ • w i - x) ∈ V i := by
    rw [map_sub, map_smul]
    simpa only [Function.comp_apply, smul_sub, inv_smul_smul₀ hr] using
      (V i).smul_mem r⁻¹ hb
  let c : F i := ⟨r⁻¹ • w i - x, hprior i hi _ hm⟩
  refine ⟨i, hi, fun ha => hx (htarget i hi ha), r, c, hr, ?_⟩
  rw [map_ratCast, ← Rat.smul_def]
  change w i = r • (x + (r⁻¹ • w i - x))
  rw [add_sub_cancel, smul_inv_smul₀ hr]


theorem rat_const {K : Type*} [Field K] (D : Derivation ℤ K K) (r : ℚ) :
    D (r : K) = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div]
  simp

/-- A nonzero Jacobian minor in at least one step of every such tower.
Use the normalized polynomial of each step. A free exponential or logarithm
has the linear equation Z-c or V-c and cannot supply the minor. -/
theorem tower_rank_two (φ : L →ₗ[ℚ] M) (V : ℕ → Submodule ℚ M)
    [∀ i, FiniteDimensional ℚ (V i)] (F : ℕ → Subfield L)
    (D E : Derivation ℤ L L) (A S : ∀ i, Derivation ℤ (F i) (F i))
    (x u a s : L) (w v : ℕ → L) (G : ∀ i, (F i)[X][X]) {n : ℕ}
    (h0 : φ x ∉ V 0) (hend : φ x ∈ V n)
    (hstep : ∀ i < n, V i ≤ V (i+1) ∧ φ (w i) ∈ V (i+1) ∧ φ (w i) ∉ V i)
    (hAx : ∀ i ≤ n, finrank ℚ (V i) ≤ i)
    (hprior : ∀ i < n, ∀ b, φ b ∈ V i → b ∈ F i)
    (htarget : ∀ i < n, IsAlgebraic (F i) x → φ x ∈ V i)
    (hA : ∀ i < n, ∀ y, D (algebraMap (F i) L y) = algebraMap (F i) L (A i y))
    (hS : ∀ i < n, ∀ y, E (algebraMap (F i) L y) = algebraMap (F i) L (S i y))
    (ha : a ≠ 0) (hs : s ≠ 0)
    (hma : ∀ i < n, a ∈ F i) (hms : ∀ i < n, s ∈ F i)
    (hDa : D a = 1) (hDs : D s = 0) (hEa : E a = 0) (hEs : E s = 1)
    (hDu : D u = u * D x) (hEu : E u = u * E x) (he : x * u = s * (x - a))
    (hv : ∀ i < n, v i ≠ 0)
    (hDv : ∀ i < n, D (v i) = v i * D (w i))
    (hEv : ∀ i < n, E (v i) = v i * E (w i))
    (hG : ∀ i < n, G i ≠ 0) (heq : ∀ i < n, atPair (G i) (w i) (v i) = 0) :
    ∃ i < n, ∃ j k l m : ℕ,
      A i (((G i).coeff j).coeff k) * S i (((G i).coeff l).coeff m) -
      S i (((G i).coeff j).coeff k) * A i (((G i).coeff l).coeff m) ≠ 0 := by
  obtain ⟨i, hi, hx, r, c, hr, hw⟩ :=
    locate φ V F x w h0 hend hstep hAx hprior htarget
  let a₀ : F i := ⟨a, hma i hi⟩
  let s₀ : F i := ⟨s, hms i hi⟩
  let f := algebraMap (F i) L
  have fa : f a₀ = a := rfl
  have fs : f s₀ = s := rfl
  have hAa : A i a₀ = 1 := f.injective (by
    rw [map_one]; exact (hA i hi a₀).symm.trans hDa)
  have hAs : A i s₀ = 0 := f.injective (by
    rw [map_zero]; exact (hA i hi s₀).symm.trans hDs)
  have hSa : S i a₀ = 0 := f.injective (by
    rw [map_zero]; exact (hS i hi a₀).symm.trans hEa)
  have hSs : S i s₀ = 1 := f.injective (by
    rw [map_one]; exact (hS i hi s₀).symm.trans hEs)
  have ha₀ : a₀ ≠ 0 := fun h => ha (fa.symm.trans (by rw [h, map_zero]))
  have hs₀ : s₀ ≠ 0 := fun h => hs (fs.symm.trans (by rw [h, map_zero]))
  refine ⟨i, hi, rank_two (A i) (S i) D E (hA i hi) (hS i hi) hAa hAs hSa hSs
    hx ha₀ hs₀ hDu hEu he (q := (r : F i)) (c := c)
    (Rat.cast_ne_zero.mpr hr) (rat_const _ r) (rat_const _ r) (hv i hi)
    ?_ ?_ (hG i hi) ?_⟩
  · rw [← hw]; exact hDv i hi
  · rw [← hw]; exact hEv i hi
  · rw [← hw]; exact heq i hi

end TowerRank
