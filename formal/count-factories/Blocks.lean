import Mathlib

/-!
# Finite blocks for geometric count tests

The input to `compile` is a table of nonnegative integer coefficients in
a tensor Bernstein expansion, plus a balance identity on the open cube.
The conclusion assigns actual words to labels, simultaneously for every bias.
The generating-series and pushdown arguments are external to this module.
-/

noncomputable section
namespace CountBlocks

open Finset

variable {I B L : Type} [Fintype I] [Fintype B] [Fintype L]

def weight (m : I → ℕ) (e : I →₀ ℕ) (p : I → ℝ) : ℝ :=
  ∏ i, p i ^ e i * (1 - p i) ^ (m i - e i)

def oddsInv (x : I → ℝ) (i : I) : ℝ := x i / (1 + x i)

theorem unscale (m : I → ℕ) (e : I →₀ ℕ) (he : ∀ i, e i ≤ m i)
    (x : I → ℝ) (hx : ∀ i, 0 < x i) :
    weight m e (oddsInv x) * (∏ i, (1 + x i) ^ m i) = ∏ i, x i ^ e i := by
  unfold weight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have h : 1 + x i ≠ 0 := by linarith [hx i]
  have hsub : 1 - oddsInv x i = 1 / (1 + x i) := by
    unfold oddsInv
    field_simp
    ring
  rw [hsub]
  unfold oddsInv
  rw [div_pow, div_pow, one_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (he i)]
  field_simp

theorem uniqueCounts (m : I → ℕ) (e : B → I →₀ ℕ) (hinj : Function.Injective e)
    (he : ∀ b i, e b i ≤ m i) (u v : B → ℕ)
    (h : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ b, (u b : ℝ) * weight m (e b) p) = ∑ b, (v b : ℝ) * weight m (e b) p) :
    u = v := by
  classical
  let poly (f : B → ℕ) : MvPolynomial I ℝ :=
    ∑ b, MvPolynomial.monomial (e b) (f b : ℝ)
  have hp : poly u = poly v := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    intro x hx
    have pos : ∀ i, 0 < x i := fun i => hx i (Set.mem_univ i)
    have range' : ∀ i, 0 < oddsInv x i ∧ oddsInv x i < 1 := by
      intro i
      have hi := pos i
      unfold oddsInv
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    have calcEval (f : B → ℕ) :
        MvPolynomial.eval x (poly f) =
        (∑ b, (f b : ℝ) * weight m (e b) (oddsInv x)) * ∏ i, (1+x i)^m i := by
      unfold poly
      rw [map_sum, sum_mul]
      apply sum_congr rfl
      intro b _
      rw [MvPolynomial.eval_monomial, mul_assoc, unscale m (e b) (he b) x pos,
          Finsupp.prod_fintype _ _ (by simp)]
    rw [calcEval, calcEval, h _ range']
  have hc (f : B → ℕ) (b : B) :
      MvPolynomial.coeff (e b) (poly f) = (f b : ℝ) := by
    simp [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hinj.eq_iff]
  funext b
  have hh := congrArg (MvPolynomial.coeff (e b)) hp
  rw [hc, hc] at hh
  exact_mod_cast hh

/-- A deterministic assignment in a single class of equiprobable words. -/
theorem allocate (W : Type) [Fintype W] (n : L → ℕ)
    (h : (∑ l, n l) = Fintype.card W) :
    ∃ f : W → L, ∀ g : L → ℝ, (∑ w, g (f w)) = ∑ l, (n l : ℝ) * g l := by
  classical
  let a : W ≃ (Σ l, Fin (n l)) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, h])
  refine ⟨fun w => (a w).1, fun g => ?_⟩
  rw [a.sum_comp (fun y => g y.1), Fintype.sum_sigma]
  simp

/-- The word assignment is independent of p. Both the open cube and the
boundary are covered by the output identity. -/
theorem compile (m : I → ℕ) (e : B → I →₀ ℕ) (hinj : Function.Injective e)
    (he : ∀ b i, e b i ≤ m i) (W : B → Type) [∀ b, Fintype (W b)]
    (n : B → L → ℕ)
    (balance : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ l, ∑ b, (n b l : ℝ) * weight m (e b) p) =
        ∑ b, (Fintype.card (W b) : ℝ) * weight m (e b) p) :
    ∃ label : ∀ b, W b → L, ∀ (p : I → ℝ) (g : L → ℝ),
      (∑ b, ∑ w, g (label b w) * weight m (e b) p) =
        ∑ l, g l * ∑ b, (n b l : ℝ) * weight m (e b) p := by
  have hc : (fun b => ∑ l, n b l) = (fun b => Fintype.card (W b)) := by
    apply uniqueCounts m e hinj he
    intro p hp
    rw [← balance p hp, sum_comm (s := (univ : Finset L))]
    simp [sum_mul]
  choose f hf using fun b => allocate (W b) (n b) (congrFun hc b)
  refine ⟨f, fun p g => ?_⟩
  simp only [← sum_mul, hf]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro b _
  ring

/-- Virtual events can overlap. Their *total* mass, with multiplicity,
is all that is needed to assign disjoint events of the same masses. -/
theorem compile_tests (m : I → ℕ) (e : B → I →₀ ℕ) (hinj : Function.Injective e)
    (he : ∀ b i, e b i ≤ m i) (W : B → Type) [∀ b, Fintype (W b)]
    (event : ∀ b, L → Finset (W b))
    (mass : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ l, ∑ b, ∑ _w ∈ event b l, weight m (e b) p) = 1)
    (total : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ b, ∑ _w : W b, weight m (e b) p) = 1) :
    ∃ label : ∀ b, W b → L, ∀ (p : I → ℝ) (g : L → ℝ),
      (∑ b, ∑ w, g (label b w) * weight m (e b) p) =
        ∑ l, g l * ∑ b, ∑ _w ∈ event b l, weight m (e b) p := by
  have bal : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ l, ∑ b, ((event b l).card : ℝ) * weight m (e b) p) =
        ∑ b, (Fintype.card (W b) : ℝ) * weight m (e b) p := by
    intro p hp
    simpa using (mass p hp).trans (total p hp).symm
  simpa using compile m e hinj he W (fun b l => (event b l).card) bal

/-- The unused factors of a common denominator turn a fraction into
a virtual event. The proof tolerates a separate factor for each period. -/
theorem clear_piece {V : Type} [DecidableEq V] (S T : Finset V)
    (h : T ⊆ S) (d : V → ℝ) (c f : ℝ) (hpiece : f * ∏ v ∈ T, d v = c) :
    c * (∏ v ∈ S \ T, d v) = f * ∏ v ∈ S, d v := by
  rw [← hpiece, mul_assoc, mul_comm (∏ v ∈ T, d v), prod_sdiff h]

/-- Replacing each factor 1-x by 1-x^a preserves the label ratios. -/
theorem power_clear {V : Type} [DecidableEq V] (S T : Finset V)
    (h : T ⊆ S) (x : V → ℝ) (a : ℕ) (c f : ℝ)
    (hpiece : f * ∏ v ∈ T, (1 - x v) = c) :
    (c * ∏ v ∈ T, ∑ j ∈ range a, x v ^ j) *
      (∏ v ∈ S \ T, (1 - x v ^ a)) = f * ∏ v ∈ S, (1 - x v ^ a) := by
  apply clear_piece S T h (fun v => 1 - x v ^ a)
  rw [← hpiece, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro v _
  linear_combination geom_sum_mul (x v) a

theorem accept_lower {V : Type} (S : Finset V) (x : V → ℝ)
    (hx : ∀ v ∈ S, 0 ≤ x v ∧ x v ≤ (1 / 4 : ℝ)) (a : ℕ) :
    1 - (S.card : ℝ) * (1 / 4 : ℝ) ^ a ≤ ∏ v ∈ S, (1 - x v ^ a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have hvx := hx v (mem_insert_self v s)
    have hlo := pow_nonneg hvx.1 a
    have hhi := pow_le_pow_left₀ hvx.1 hvx.2 a
    have hle : (1 / 4 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr := ih fun i hi => hx i (mem_insert_of_mem hi)
    rw [prod_insert hv, card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by linarith))
    have hprod : 0 ≤ x v ^ a * ((s.card : ℝ) * (1 / 4 : ℝ) ^ a) := by positivity
    nlinarith

theorem retry_sum (D b : ℝ) (hp : 0 < D) (hle : D ≤ 1) :
    HasSum (fun n : ℕ => (1 - D) ^ n * (b * D)) b := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hle)
    (show 1 - D < 1 by linarith)).mul_right (b * D)
  rwa [show (1 - (1 - D))⁻¹ * (b * D) = b by
    rw [sub_sub_cancel]
    field_simp] at h

theorem retry_bound (D : ℝ) (hlo : 1 / 2 ≤ D) (hhi : D ≤ 1) (t : ℕ) :
    (1 - D) ^ t ≤ (1 / 2 : ℝ) ^ t :=
  pow_le_pow_left₀ (by linarith) (by linarith) t

theorem paired_budget (x : ℝ) :
    (1 + x) / (1 - x * (1 - x)) ≤ 1 + 2 / Real.sqrt 3 := by
  have hx : 0 < 1 - x * (1 - x) := by nlinarith [sq_nonneg (x - 1/2)]
  have ha : 0 < Real.sqrt 3 := by positivity
  have hr : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ hx]
  have heq : (1 + 2 / Real.sqrt 3) * (1 - x * (1 - x)) - (1 + x)
      = (1 + 2 / Real.sqrt 3) * (x + 1 - Real.sqrt 3)^2 := by
    field_simp
    ring_nf
    nlinarith [congrArg (fun z : ℝ => z * x) hr, congrArg (fun z : ℝ => z * Real.sqrt 3) hr]
  exact sub_nonneg.mp (heq.symm ▸ (show 0 ≤ (1 + 2 / Real.sqrt 3) *
      (x + 1 - Real.sqrt 3)^2 by positivity))

end CountBlocks
