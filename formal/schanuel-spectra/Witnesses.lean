import Separation
import Science

/-! Rational enclosures, real roots and conditional joint independence.
The Taylor estimates and the intermediate value proof are unconditional. -/
noncomputable section

namespace Witnesses

open FixedValues Separation Finset Polynomial

/-- Taylor expansion at x/4, with enough uniform slack for 0 ≤ x ≤ 4. -/
def approxExp (x : ℝ) := ∑ m ∈ range 8, (x/4)^m / (m.factorial : ℝ)

theorem small_bound (x : ℝ) (h : 0 ≤ x ∧ x ≤ 4) :
    |Real.exp (x/4) - approxExp x| ≤ 1/30000 := by
  have ht : |x/4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  apply (Real.exp_bound ht (show 0 < 8 by decide)).trans
  have hp : |x/4|^8 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
  norm_num [Nat.factorial]
  linarith

theorem bracket (x : ℝ) (h : 0 ≤ x ∧ x ≤ 4) (hp : 1/30000 ≤ approxExp x) :
    (approxExp x - 1/30000)^4 ≤ Real.exp x ∧ Real.exp x ≤ (approxExp x + 1/30000)^4 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (small_bound x h)
  have he : Real.exp x = Real.exp (x/4)^4 := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring
  rw [he]
  exact ⟨pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith) _,
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _⟩

def residual : Fin 5 → ℝ → ℝ → ℝ
  | 0, x, u => (1+2*x) - (3-2*x)*u
  | 1, x, u => x*u-(1-x)
  | 2, x, u => (4+3*x) - (4-x)*u
  | 3, x, u => (x-2)*u-(x+2)
  | 4, x, u => (x+x^3-2)*u-(x+x^3+2)

def equation (i : Fin 5) (x : ℝ) := residual i x (Real.exp x)

set_option maxHeartbeats 2400000 in
theorem sign_low (i : Fin 5) : equation i (low i) < 0 := by
  have h := bracket (low i) (by fin_cases i <;> norm_num [low])
    (by fin_cases i <;> norm_num [low, approxExp, sum_range_succ, Nat.factorial])
  unfold equation
  fin_cases i <;> norm_num [residual, low, approxExp, sum_range_succ, Nat.factorial] at h ⊢
    <;> linarith

set_option maxHeartbeats 2400000 in
theorem sign_high (i : Fin 5) : 0 < equation i (high i) := by
  have h := bracket (high i) (by fin_cases i <;> norm_num [high])
    (by fin_cases i <;> norm_num [high, approxExp, sum_range_succ, Nat.factorial])
  unfold equation
  fin_cases i <;> norm_num [residual, high, approxExp, sum_range_succ, Nat.factorial] at h ⊢
    <;> linarith

theorem equation_kernel (i : Fin 5) (x : ℝ) (h : equation i x = 0) :
    Complex.exp (x : ℂ) = kernel i x := by
  rw [ker_eq, ← Complex.ofReal_exp]
  have e : (Real.exp x : ℂ) * aeval (x : ℂ) (botP i) = aeval (x : ℂ) (topP i) := by
    have f := congrArg (fun a : ℝ => (a : ℂ)) h
    fin_cases i <;> norm_num [equation, residual, topP, botP] at f ⊢ <;>
      first | linear_combination f | linear_combination -f
  have hn : aeval (x : ℂ) (botP i) ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at e
    apply one_ne_zero (α := ℂ)
    fin_cases i <;> norm_num [topP, botP] at hb e
    · linear_combination (hb - e)/4
    · subst x
      norm_num at e
    · linear_combination (3*hb - e)/16
    · linear_combination (-e - hb)/4
    · linear_combination (-e - hb)/4
  exact (eq_div_iff hn).mpr e

theorem exists_residual (i : Fin 5) : ∃ x : ℝ, ((low i : ℝ) < x ∧ x < (high i : ℝ)) ∧
    equation i x = 0 := by
  have hc : Continuous (equation i) := by fin_cases i <;> unfold equation <;> simp [residual] <;> fun_prop
  have h : (low i : ℝ) ≤ high i := by fin_cases i <;> norm_num [low, high]
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo h hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (equation i (low i)) (equation i (high i)) from
      ⟨sign_low i, sign_high i⟩)
  exact ⟨x, hx, he⟩

theorem exists_root (i : Fin 5) : ∃ x : ℝ, ((low i : ℝ) < x ∧ x < (high i : ℝ)) ∧
    Complex.exp (x : ℂ) = kernel i x := by
  obtain ⟨x,hx,he⟩ := exists_residual i
  exact ⟨x, hx, equation_kernel i x he⟩

theorem five_witnesses (sc : SchanuelStatement) :
    ∃ x : Fin 5 → ℝ,
      (∀ i, (low i : ℝ) < x i ∧ x i < (high i : ℝ)) ∧
      (∀ i, Complex.exp (x i : ℂ) = kernel i (x i)) ∧
      AlgebraicIndependent ℚ (fun i => (x i : ℂ)) := by
  choose x hx he using exists_root
  exact ⟨x, hx, he, five_from_intervals sc _ he (by simpa using hx)⟩

open IntermediateField ScalarLaws

/-- Return to the units in the observable column of the table. -/
def observables (x : Fin 5 → ℝ) : Fin 5 → ℂ :=
  ![(x 0 : ℂ)-1/2, (x 1 : ℂ), (x 2 : ℂ)/2, (x 3 : ℂ)/2, (x 4 : ℂ)]

theorem undo_scaling (x : Fin 5 → ℝ) (hx : AlgebraicIndependent ℚ (fun i => (x i : ℂ))) :
    AlgebraicIndependent ℚ (observables x) := by
  let E := adjoin ℚ (Set.range (observables x))
  have hm (i : Fin 5) : observables x i ∈ E := subset_adjoin _ _ ⟨i,rfl⟩
  have ht : (2 : ℂ) ∈ E := by simp
  have hz (i : Fin 5) : (x i : ℂ) ∈ E := by
    fin_cases i
    · simpa [observables] using E.add_mem (hm 0) (E.div_mem E.one_mem ht)
    · exact hm 1
    · simpa [observables] using E.mul_mem (hm 2) ht
    · simpa [observables] using E.mul_mem (hm 3) ht
    · exact hm 4
  let y : Fin 5 → E := fun i => ⟨_, hz i⟩
  have h : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp E.val hx
  apply independent_of_trdeg
  simpa [E] using h.cardinalMk_le_trdeg

/-- The five physical equations in the order of the table. -/
def Models (x : Fin 5 → ℝ) : Prop :=
  let m := x 0 - 1/2
  let t := x 2 / 2
  m = Real.tanh (m/2 + 1/4) ∧
  x 1 = sigmoid (-(x 1)) ∧
  (Real.exp (2*t) + 1) / (Real.exp (2*t) - 1) - 1/t = 1/2 ∧
  2 = x 3 * Real.tanh (x 3/2) ∧
  2 = (x 4 + (x 4)^3) * Real.tanh (x 4/2)

theorem to_models (x : Fin 5 → ℝ) (hp : 0 < x 2) (he : ∀ i, equation i (x i) = 0) :
    Models x := by
  unfold Models
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := he 0
    norm_num [equation, residual] at h
    rw [tanh_double, show 2*((x 0-1/2)/2+1/4) = x 0 by ring]
    have ha := Real.exp_pos (x 0)
    field_simp
    linarith only [h]
  · have h := he 1
    norm_num [equation, residual] at h
    rw [sigmoid, Real.exp_neg]
    have ha := Real.exp_pos (x 1)
    field_simp
    linarith only [h]
  · have h := he 2
    norm_num [equation, residual] at h
    rw [langevin_iff (half_pos hp), show 2*(x 2/2) = x 2 by ring]
    linarith only [h]
  · have h := he 3
    norm_num [equation, residual] at h
    simpa using (waves_iff (x 3) 0 2).mpr (by norm_num; linarith only [h])
  · have h := he 4
    norm_num [equation, residual] at h
    simpa using (waves_iff (x 4) 1 2).mpr (by norm_num; linarith only [h])

theorem five_observables (sc : SchanuelStatement) :
    ∃ x : Fin 5 → ℝ, (∀ i, (low i : ℝ) < x i ∧ x i < (high i : ℝ)) ∧ Models x ∧
      AlgebraicIndependent ℚ (observables x) := by
  choose x hx he using exists_residual
  have hp : 0 < x 2 := lt_trans (by change (0 : ℝ) < ((359/100 : ℚ) : ℝ); norm_num) (hx 2).1
  refine ⟨x, hx, to_models x hp he, undo_scaling x ?_⟩
  exact five_from_intervals sc _ (fun i => equation_kernel i _ (he i)) (by simpa using hx)

end Witnesses
