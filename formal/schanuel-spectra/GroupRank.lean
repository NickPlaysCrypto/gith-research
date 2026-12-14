import Mathlib

/-!
# The normalized polynomial for a discrete distribution of fields

The linear term in Z is A(T), and the constant term in Z is B(T).
Here bᵢ is the scaled weight s pᵢ. We prove irreducibility and compute
the rank of the actual coefficient map for arbitrary group count.
-/

noncomputable section

namespace GroupRank

open Polynomial Finset

variable {d : ℕ} {K : Type*} [Field K]

def den (r : Fin d → K) : K[X] := ∏ i, (X + C (r i))

def num (r b : Fin d → K) : K[X] :=
  ∑ i, C (b i * r i) * ∏ j ∈ univ.erase i, (X + C (r j))

def gap (r : Fin d → K) (i : Fin d) : K :=
  ∏ j ∈ univ.erase i, (-r i + r j)

theorem gap_ne {r : Fin d → K} (hr : Function.Injective r) (i : Fin d) :
    gap r i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj h
  exact (mem_erase.mp hj).1 (hr (neg_add_eq_zero.mp h).symm)

theorem den_degree (r : Fin d → K) : (den r).natDegree = d := by
  unfold den
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp

theorem num_degree (r b : Fin d → K) : (num r b).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp [card_erase_of_mem]

theorem eval_den (r : Fin d → K) (t : K) :
    (den r).eval t = ∏ j, (t + r j) := by
  simp [den, eval_prod]

theorem eval_num (r b : Fin d → K) (t : K) :
    (num r b).eval t = ∑ i, b i * r i * ∏ j ∈ univ.erase i, (t + r j) := by
  simp [num, eval_finsetSum, eval_prod]

theorem residue (r b : Fin d → K) (i : Fin d) :
    (num r b).eval (-r i) = b i * r i * gap r i := by
  rw [eval_num, sum_eq_single i]
  · rfl
  · intro j _ h
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, mem_univ i⟩) (neg_add_cancel (r i)), mul_zero]
  · simp

theorem coprime {r b : Fin d → K} (hr : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    IsCoprime (den r) (num r b) := by
  apply IsCoprime.prod_left
  intro i _
  rw [show X + C (r i) = X - C (-r i) by simp,
    (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def, residue]
  exact mul_ne_zero (mul_ne_zero (hb i) (hn i)) (gap_ne hr i)

theorem group_irreducible {r b : Fin d → K} (hr : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    Irreducible (C (den r) * X + C (num r b)) := by
  have h : den r ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun i _ => (monic_X_add_C _).ne_zero
  exact irreducible_C_mul_X_add_C h (coprime hr hn hb).isRelPrime

/-- Clearing the denominators loses no roots away from the poles. -/
theorem clear_groups (r b : Fin d → K) (t z : K) (ht : ∀ i, t + r i ≠ 0) :
    z + (∑ i, b i * r i / (t + r i)) = 0 ↔
      z * (den r).eval t + (num r b).eval t = 0 := by
  have ha : (den r).eval t ≠ 0 := by
    rw [eval_den]
    exact prod_ne_zero_iff.mpr fun i _ => ht i
  have h : (∑ i, b i * r i / (t + r i)) * (den r).eval t = (num r b).eval t := by
    rw [sum_mul, eval_num, eval_den]
    apply sum_congr rfl
    intro i _
    rw [← mul_prod_erase univ (fun j => t + r j) (mem_univ i), ← mul_assoc,
      div_mul_cancel₀ _ (ht i)]
  rw [← h, ← add_mul, mul_eq_zero, or_iff_left ha]

/-- Coordinates are rates and scaled weights, so no simplex constraint remains. -/
abbrev Params (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

abbrev Coeff (d : ℕ) := Fin (d+1) → ℝ

def coeffs (y : Params d) : Coeff d × Coeff d :=
  (fun i => (den y.1).coeff i.val, fun i => (num y.1 y.2).coeff i.val)

def readPoly (t : ℝ) (w : Coeff d) : ℝ := ∑ i, w i * t ^ i.val

theorem read_eq (t : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    readPoly t (fun i : Fin (d+1) => p.coeff i.val) = p.eval t := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Fin.sum_univ_eq_sum_range (fun j => p.coeff j * t ^ j) (d+1)

theorem smooth_prod (s : Finset (Fin d)) (n : ℕ) :
    Differentiable ℝ (fun y : Params d => (∏ i ∈ s, (X + C (y.1 i))).coeff n) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp only [prod_empty]; fun_prop
  | @insert i s hi ih =>
    simp only [prod_insert hi, mul_comm (X + C _), mul_add, coeff_add, coeff_mul_C]
    cases n with
    | zero =>
      simp only [coeff_mul_X_zero, zero_add]
      exact (ih 0).mul (by fun_prop)
    | succ n =>
      simp only [coeff_mul_X]
      exact (ih n).add ((ih _).mul (by fun_prop))

theorem smooth_coeffs : Differentiable ℝ (coeffs (d := d)) := by
  refine Differentiable.prodMk ?_ ?_
  · exact differentiable_pi.mpr fun i => smooth_prod univ i.val
  · apply differentiable_pi.mpr
    intro i
    simp only [num, finsetSum_coeff, coeff_C_mul]
    apply Differentiable.fun_sum
    intro j _
    exact Differentiable.mul (by fun_prop) (smooth_prod (univ.erase j) i.val)

/-- A direction in the kernel stays invisible after applying a differentiable reader. -/
theorem invisible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Params d → E} {y v : Params d} (hf : DifferentiableAt ℝ F y)
    (hv : fderiv ℝ F y v = 0) (g : E → ℝ) (hg : DifferentiableAt ℝ g (F y)) :
    HasDerivAt (fun t : ℝ => g (F (y + t • v))) 0 0 := by
  let l := fun t : ℝ => y + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [l, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have h : HasFDerivAt F (fderiv ℝ F y) (l 0) := by
    simpa [l] using hf.hasFDerivAt
  have h' : HasFDerivAt g (fderiv ℝ g (F y)) (F (l 0)) := by
    simpa [l] using hg.hasFDerivAt
  simpa only [Function.comp_def, hv, map_zero, l] using
    h'.comp_hasDerivAt 0 (h.comp_hasDerivAt 0 hl)

/-- At a fixed test point -rᵢ the differential of the denominator kills
all rate variations except the ith. -/
theorem den_direction (y v : Params d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => (den (y + t • v).1).eval (-y.1 i))
      (v.1 i * gap y.1 i) 0 := by
  let a := fun t : ℝ => ∏ j ∈ univ.erase i, (-y.1 i + (y.1 j + t * v.1 j))
  have ha : DifferentiableAt ℝ a 0 := by unfold a; fun_prop
  have h : (fun t : ℝ => (den (y + t • v).1).eval (-y.1 i)) =
      fun t => t * v.1 i * a t := by
    funext t
    rw [eval_den, ← mul_prod_erase univ _ (mem_univ i)]
    simp [a]
  rw [h]
  simpa [a, gap] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v.1 i)).fun_mul ha.hasDerivAt

theorem derivative_injective (y : Params d) (hr : Function.Injective y.1)
    (hn : ∀ i, y.1 i ≠ 0) : Function.Injective (fderiv ℝ coeffs y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv₁ : v.1 = 0 := by
    funext i
    have h := invisible (smooth_coeffs y) hv (fun w => readPoly (-y.1 i) w.1)
      (by unfold readPoly; fun_prop)
    have he (z : Params d) : readPoly (-y.1 i) (coeffs z).1 = (den z.1).eval (-y.1 i) :=
      read_eq _ _ (den_degree _).le
    simp only [he] at h
    exact (mul_eq_zero.mp ((den_direction y v i).unique h)).resolve_right (gap_ne hr i)
  have hv₂ : v.2 = 0 := by
    funext i
    have h := invisible (smooth_coeffs y) hv (fun w => readPoly (-y.1 i) w.2)
      (by unfold readPoly; fun_prop)
    have he (z : Params d) : readPoly (-y.1 i) (coeffs z).2 = (num z.1 z.2).eval (-y.1 i) :=
      read_eq _ _ (num_degree _ _)
    simp only [he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hv₁,
      smul_zero, add_zero, residue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v.2 i)).const_add (y.2 i)).mul_const
      (y.1 i)).mul_const (gap y.1 i)
    have hz := (mul_eq_zero.mp (h'.unique h)).resolve_right (gap_ne hr i)
    simpa using (mul_eq_zero.mp hz).resolve_right (hn i)
  exact Prod.ext hv₁ hv₂

theorem coefficient_rank (y : Params d) (hr : Function.Injective y.1)
    (hn : ∀ i, y.1 i ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ coeffs y).toLinearMap) = 2*d := by
  rw [LinearMap.finrank_range_of_inj (derivative_injective y hr hn)]
  simp [Params, Module.finrank_prod, two_mul]

/-- No differentiable factorization of the normalized coefficient map
through fewer than 2d real coordinates, even locally. -/
theorem factor_bound {k : ℕ} (y : Params d) (hr : Function.Injective y.1)
    (hn : ∀ i, y.1 i ≠ 0) {f : Params d → Fin k → ℝ}
    {g : (Fin k → ℝ) → Coeff d × Coeff d} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g (f y)) (he : coeffs =ᶠ[nhds y] g ∘ f) : 2*d ≤ k := by
  have h := derivative_injective y hr hn
  rw [he.fderiv_eq, fderiv_comp y hg hf] at h
  have hi : Function.Injective (fderiv ℝ f y).toLinearMap := by
    intro u v e
    exact h (congrArg (fderiv ℝ g (f y)) e)
  simpa [Params, Module.finrank_prod, two_mul] using LinearMap.finrank_le_finrank_of_injective hi

end GroupRank
