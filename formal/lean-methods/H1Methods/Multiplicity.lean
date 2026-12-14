import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite spectral overlaps and multiplicity counts (atlas R07, A28).

Inspired by the capped weight and the two cutoffs in Anthropic's Zeta23 proofs
`rank_trace_mult_k_le`, `sum_kc_two_nat`, `sum_kc_three_nat`, `mult_two`, `mult_three`.
* https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ZeroSide/RankTraceMult.lean
* https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ZeroSide/Mult.lean

The proof averages a scalar inequality over the squared overlaps between
two eigenbases. It handles rectangular real or complex Gram factors via
their characteristic polynomials. For a zero-counting application one
still needs the block construction, column norm bounds, positive index
budget and trace and energy estimates. The results here are finite.
-/

namespace H1Methods.Multiplicity

/-- Capped quadratic payoff. -/
noncomputable def weight (c x : ℝ) : ℝ := c ^ 2 - (max (c - x) 0) ^ 2

theorem weight_mono (c : ℝ) : Monotone (weight c) := by
  intro x y hxy
  exact sub_le_sub_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hxy c) le_rfl) 2) _

theorem weight_zero {c : ℝ} (hc : 0 ≤ c) : weight c 0 = 0 := by
  simp [weight, max_eq_left hc]

/-- A supporting line with slope `2t`. -/
theorem weight_support (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weight c x ≤ c ^ 2 + t ^ 2 - 2 * t * (c - x) := by
  unfold weight
  nlinarith [sq_nonneg (max (c - x) 0 - t),
    mul_le_mul_of_nonneg_left (le_max_left (c - x) 0) ht]

/-- Take the supporting line at the weighted mean. -/
theorem weight_average {ι : Type*} [Fintype ι] (c : ℝ) (w p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ i, w i * weight c (p i) ≤ weight c (∑ i, w i * p i) := by
  let t := max (c - ∑ i, w i * p i) 0
  calc
    _ ≤ ∑ i, (w i * (c ^ 2 + t ^ 2 - 2 * t * c) + (2 * t) * (w i * p i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (weight_support c (p i)
        (show 0 ≤ t from le_max_right _ _)) (hw i)).trans_eq ?_
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs]
      unfold t weight
      rcases le_total 0 (c - ∑ i, w i * p i) with h | h
      · rw [max_eq_left h]
        ring
      · rw [max_eq_right h]
        ring

/-- Squared overlaps of orthonormal bases have these marginal sums. -/
def overlap {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧ (∀ j, ∑ i, w i j = 1)

variable {ι : Type*} [Fintype ι] {w v : ι → ι → ℝ}

theorem sum_rows (hw : overlap w) (f : ι → ℝ) :
    ∑ i, ∑ j, w i j * f i = ∑ i, f i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, hw.2.1, one_mul]

theorem sum_cols (hw : overlap w) (f : ι → ℝ) :
    ∑ i, ∑ j, w i j * f j = ∑ j, f j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hw.2.2, one_mul]

/-- Replace eigenvalues by upper bounds on the diagonal of a Gram matrix. -/
theorem diagonal_payoff (c : ℝ) (hv : overlap v) {p d : ι → ℝ}
    (hd : ∀ i, ∑ j, v i j * p j ≤ d i) :
    ∑ j, weight c (p j) ≤ ∑ i, weight c (d i) := by
  rw [← sum_cols hv (fun j ↦ weight c (p j))]
  exact Finset.sum_le_sum fun i _ ↦
    (weight_average c (v i) p (hv.1 i) (hv.2.1 i)).trans (weight_mono c (hd i))

/-- A positive signed summand can cost at most one full cap. Nonpositive
summands need no correction, even when they change the sign of the sum. -/
theorem signed_payoff {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (q : ℝ) :
    2 * c * (p + q) - (p + q) ^ 2 ≤
      weight c p + c ^ 2 * (if 0 < q then 1 else 0) := by
  split
  · have hn := weight_mono c hp
    rw [weight_zero hc] at hn
    nlinarith [sq_nonneg (c - (p + q))]
  next h =>
    rw [mul_zero, add_zero]
    refine le_trans ?_ (weight_mono c (show p + q ≤ p by linarith))
    unfold weight
    rcases le_total 0 (c - (p + q)) with hs | hs
    · rw [max_eq_left hs]
      exact le_of_eq (by ring)
    · rw [max_eq_right hs]
      nlinarith [sq_nonneg (c - (p + q))]

/-- Squared Frobenius norm of the sum in spectral coordinates. The cross
term uses both bases, so no simultaneous diagonalization is required. -/
noncomputable def energy (w : ι → ι → ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (p i + q j) ^ 2

/-- Average the scalar inequality over overlaps of the two eigenbases.
This avoids a sorting or eigenvalue rearrangement argument. -/
theorem spectral_payoff {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (q : ι → ℝ)
    (hw : overlap w) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * ((∑ i, p i) + ∑ j, q j) - energy w p q ≤
      (∑ i, weight c (p i)) + c ^ 2 * ((Finset.univ.filter fun i ↦ 0 < q i).card : ℝ) := by
  have h : ∀ i j, 2 * c * (w i j * p i + w i j * q j) - w i j * (p i + q j) ^ 2 ≤
      w i j * weight c (p i) + c ^ 2 * (w i j * (if 0 < q j then 1 else 0)) := by
    intro i j
    linarith only [mul_le_mul_of_nonneg_left (signed_payoff hc (hp i) (q j)) (hw.1 i j)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h i j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [sum_rows hw p, sum_cols hw q, sum_rows hw (fun i ↦ weight c (p i)),
    sum_cols hw (fun j ↦ if 0 < q j then (1 : ℝ) else 0), Finset.sum_boole] at hs
  exact hs

/-- Transfer a positive index budget and a Gram diagonal bound to a family
of capped trace inequalities, uniformly in the cutoff. -/
theorem trace_weight {p q d : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hw : overlap w)
    (hv : overlap v) (hd : ∀ i, ∑ j, v i j * p j ≤ d i)
    {b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < q i).card ≤ b)
    {c : ℝ} (hc : 0 ≤ c) :
    2 * c * ((∑ i, p i) + ∑ j, q j) - energy w p q ≤
      (∑ i, weight c (d i)) + c ^ 2 * b :=
  (spectral_payoff hp q hw hc).trans (add_le_add (diagonal_payoff c hv hd)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (sq_nonneg c)))

/-- Excess over a cutoff. Zero entries can represent padding. -/
def excess (k : ℕ) (m : ι → ℕ) : ℕ := ∑ i, (m i - k)

/-- Keep track of the full loss from multiplicities above two. -/
theorem weight_two (n : ℕ) :
    weight 2 n + 2 * ((n - 2 : ℕ) : ℝ) =
      2 * (n : ℝ) + (if n = 1 then 1 else 0) := by
  rcases n with _ | _ | n
  · norm_num [weight]
  · norm_num [weight]
  · have h : (2 : ℝ) ≤ ↑(n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
    unfold weight
    rw [max_eq_right (sub_nonpos.mpr h)]
    simp
    ring

/-- The third cutoff also charges one unit for each copy beyond three. -/
theorem weight_three (n : ℕ) :
    weight 3 n + 2 * ((n - 2 : ℕ) : ℝ) + ((n - 3 : ℕ) : ℝ) =
      3 * (n : ℝ) + 2 * (if 0 < n then 1 else 0) := by
  rcases n with _ | _ | _ | n
  · norm_num [weight]
  · norm_num [weight]
  · norm_num [weight]
  · have h : (3 : ℝ) ≤ ↑(n + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 n
    unfold weight
    rw [max_eq_right (sub_nonpos.mpr h)]
    simp
    ring

/-- `N` counts with multiplicity and `b` counts distinct signed pairs.
At the second cutoff, each pair consumes two slots. -/
theorem simple_count {m : ι → ℕ} {N b : ℕ} {T E : ℝ}
    (hN : (∑ i, m i) + 2 * b ≤ N)
    (h : 4 * T - E ≤ (∑ i, weight 2 (m i)) + 4 * b) :
    4 * T - E - 2 * N + 2 * excess 2 m ≤
      ((Finset.univ.filter fun i ↦ m i = 1).card : ℝ) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ weight_two (m i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole] at hsum
  have hmass : (∑ i, (m i : ℝ)) + 2 * b ≤ (N : ℝ) := by exact_mod_cast hN
  unfold excess
  rw [Nat.cast_sum]
  linarith

/-- Distinct entries include both members of each signed pair. Retain
a unit of slack per pair as well as the two excess terms. -/
theorem distinct_count {m : ι → ℕ} {N b : ℕ} {T E : ℝ}
    (hN : (∑ i, m i) + 2 * b ≤ N)
    (h : 6 * T - E ≤ (∑ i, weight 3 (m i)) + 9 * b) :
    6 * T - E - 3 * N + 2 * excess 2 m + excess 3 m + b ≤
      2 * (((Finset.univ.filter fun i ↦ 0 < m i).card : ℝ) + 2 * b) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ weight_three (m i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hsum
  have hmass : (∑ i, (m i : ℝ)) + 2 * b ≤ (N : ℝ) := by exact_mod_cast hN
  unfold excess
  rw [Nat.cast_sum, Nat.cast_sum]
  linarith

/-- Combine both cutoffs with a lower trace estimate and an upper energy
estimate. The additive errors bound `N - T` and `3E - 4N` respectively. -/
theorem counts_of_weight {m : ι → ℕ} {N b : ℕ} {T E : ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → 2 * c * T - E ≤
      (∑ i, weight c (m i)) + c ^ 2 * b)
    (hN : (∑ i, m i) + 2 * b ≤ N) {u e : ℝ}
    (hT : (N : ℝ) - u ≤ T) (hE : 3 * E ≤ 4 * N + e) :
    (2 * (N : ℝ) + 6 * excess 2 m ≤
      3 * (Finset.univ.filter fun i ↦ m i = 1).card + 12 * u + e) ∧
    (5 * (N : ℝ) + 6 * excess 2 m + 3 * excess 3 m + 3 * b ≤
      6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * (b : ℝ)) + 18 * u + e) := by
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  norm_num only at h2 h3
  constructor
  · linarith only [hT, hE, simple_count hN h2]
  · linarith only [hT, hE, distinct_count hN h3]


/-- At the ideal trace and energy thresholds, at least two thirds are
simple and at least five sixths are distinct. There is no division by N. -/
theorem ratios_of_weight {m : ι → ℕ} {N b : ℕ} {T E : ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → 2 * c * T - E ≤
      (∑ i, weight c (m i)) + c ^ 2 * b)
    (hN : (∑ i, m i) + 2 * b ≤ N) (hT : (N : ℝ) ≤ T) (hE : 3 * E ≤ 4 * N) :
    2 * N ≤ 3 * (Finset.univ.filter fun i ↦ m i = 1).card ∧
    5 * N ≤ 6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * b) := by
  obtain ⟨h₁, h₂⟩ := counts_of_weight h hN (u := 0) (e := 0)
    (by simpa using hT) (by simpa using hE)
  simp only [mul_zero, add_zero] at h₁ h₂
  have h₁' : 2 * N + 6 * excess 2 m ≤ 3 * (Finset.univ.filter fun i ↦ m i = 1).card := by
    exact_mod_cast h₁
  have h₂' : 5 * N + 6 * excess 2 m + 3 * excess 3 m + 3 * b ≤
      6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * b) := by
    exact_mod_cast h₂
  omega

/-- Transfer the trace and energy bounds from spectral overlap data. -/
theorem spectral_counts {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hw : overlap w)
    (hv : overlap v) {m : ι → ℕ} (hd : ∀ i, ∑ j, v i j * p j ≤ (m i : ℝ))
    {N b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < q i).card ≤ b)
    (hN : (∑ i, m i) + 2 * b ≤ N) {u e : ℝ}
    (hT : (N : ℝ) - u ≤ (∑ i, p i) + ∑ i, q i)
    (hE : 3 * energy w p q ≤ 4 * N + e) :
    (2 * (N : ℝ) + 6 * excess 2 m ≤
      3 * (Finset.univ.filter fun i ↦ m i = 1).card + 12 * u + e) ∧
    (5 * (N : ℝ) + 6 * excess 2 m + 3 * excess 3 m + 3 * b ≤
      6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * (b : ℝ)) + 18 * u + e) :=
  counts_of_weight (fun _ hc ↦ trace_weight hp hw hv hd hb hc) hN hT hE

/-- Ideal ratios from the two overlap arrays alone. -/
theorem spectral_ratios {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hw : overlap w)
    (hv : overlap v) {m : ι → ℕ} (hd : ∀ i, ∑ j, v i j * p j ≤ (m i : ℝ))
    {N b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < q i).card ≤ b)
    (hN : (∑ i, m i) + 2 * b ≤ N)
    (hT : (N : ℝ) ≤ (∑ i, p i) + ∑ i, q i)
    (hE : 3 * energy w p q ≤ 4 * N) :
    2 * N ≤ 3 * (Finset.univ.filter fun i ↦ m i = 1).card ∧
    5 * N ≤ 6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * b) :=
  ratios_of_weight (fun _ hc ↦ trace_weight hp hw hv hd hb hc) hN hT hE

open Matrix Unitary
open scoped ComplexOrder

variable [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]

/-- The squared entries of a unitary matrix are doubly stochastic. -/
theorem unitary_overlap (U : unitary (Matrix ι ι 𝕜)) :
    overlap (fun i j ↦ ‖(U : Matrix ι ι 𝕜) i j‖ ^ 2) := by
  refine ⟨fun _ _ ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := congrArg (fun A : Matrix ι ι 𝕜 ↦ A i i) (coe_mul_star_self U)
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [coe_star, star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      starRingEnd_apply, Matrix.one_apply_eq, RCLike.ofReal_sum, RCLike.ofReal_pow,
      RCLike.ofReal_one, ← RCLike.mul_conj] using h
  · have h := congrArg (fun A : Matrix ι ι 𝕜 ↦ A j j) (coe_star_mul_self U)
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      starRingEnd_apply, Matrix.one_apply_eq, RCLike.ofReal_sum, RCLike.ofReal_pow,
      RCLike.ofReal_one, ← RCLike.conj_mul] using h

/-- The diagonal is a mixture of the eigenvalues. -/
theorem diagonal_mixture {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (i : ι) :
    ∑ j, ‖hP.eigenvectorUnitary i j‖ ^ 2 * hP.eigenvalues j = RCLike.re (P i i) := by
  conv_rhs => rw [hP.spectral_theorem, conjStarAlgAut_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, Function.comp_apply, star_eq_conjTranspose, conjTranspose_apply,
    mul_right_comm, ← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Squared Frobenius norm. -/
noncomputable def frobeniusSq (A : Matrix ι ι 𝕜) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

omit [DecidableEq ι] in
theorem frobenius_trace (A : Matrix ι ι 𝕜) :
    (frobeniusSq A : 𝕜) = (A * star A).trace := by
  simp only [frobeniusSq, trace, diag_apply, Matrix.mul_apply, star_eq_conjTranspose,
    conjTranspose_apply, RCLike.ofReal_sum, RCLike.ofReal_pow, ← RCLike.mul_conj,
    starRingEnd_apply]

theorem frobenius_unitary (U V : unitary (Matrix ι ι 𝕜)) (A : Matrix ι ι 𝕜) :
    frobeniusSq (star (U : Matrix ι ι 𝕜) * A * (V : Matrix ι ι 𝕜)) = frobeniusSq A := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have hUV (T : unitary (Matrix ι ι 𝕜)) :
      (T : Matrix ι ι 𝕜) * star (T : Matrix ι ι 𝕜) = 1 := coe_mul_star_self T
  rw [frobenius_trace, frobenius_trace, star_mul, star_mul, star_star,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Matrix ι ι 𝕜), hUV,
    Matrix.mul_one, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    hUV, Matrix.one_mul]

/-- In mixed eigenbases each entry is the overlap multiplied by the sum
of the two eigenvalues. -/
theorem mixed_entry {P Q : Matrix ι ι 𝕜} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (i j : ι) :
    (star (hP.eigenvectorUnitary : Matrix ι ι 𝕜) * (P + Q) *
      (hQ.eigenvectorUnitary : Matrix ι ι 𝕜)) i j =
      (star (hP.eigenvectorUnitary : Matrix ι ι 𝕜) *
        (hQ.eigenvectorUnitary : Matrix ι ι 𝕜)) i j *
      ((hP.eigenvalues i + hQ.eigenvalues j : ℝ) : 𝕜) := by
  have h₁ := hP.spectral_theorem
  have h₂ := hQ.spectral_theorem
  rw [conjStarAlgAut_apply] at h₁ h₂
  have hL := congrArg (fun A ↦ star (hP.eigenvectorUnitary : Matrix ι ι 𝕜) * A) h₁
  have hR := congrArg (fun A ↦ A * (hQ.eigenvectorUnitary : Matrix ι ι 𝕜)) h₂
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, coe_star_mul_self, Matrix.one_mul] at hL
  rw [Matrix.mul_assoc, coe_star_mul_self, Matrix.mul_one] at hR
  rw [Matrix.mul_add, Matrix.add_mul, hL, Matrix.mul_assoc (star _) Q, hR,
    Matrix.mul_assoc (diagonal _), ← Matrix.mul_assoc (star _) _ (diagonal _)]
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Function.comp_apply, RCLike.ofReal_add]
  ring

/-- The scalar energy formula for two arbitrary Hermitian matrices. -/
theorem energy_eq_frobenius {P Q : Matrix ι ι 𝕜} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    energy (fun i j ↦ ‖(star hP.eigenvectorUnitary * hQ.eigenvectorUnitary :
      unitary (Matrix ι ι 𝕜)) i j‖ ^ 2) hP.eigenvalues hQ.eigenvalues = frobeniusSq (P + Q) := by
  rw [← frobenius_unitary hP.eigenvectorUnitary hQ.eigenvectorUnitary (P + Q)]
  unfold energy frobeniusSq
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixed_entry hP hQ, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  rfl

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A rectangular Gram factor gives the same total for any eigenvalue
payoff vanishing at zero. Extra zero roots cancel without interpolation. -/
theorem gram_sum (W : Matrix ι κ 𝕜) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((posSemidef_self_mul_conjTranspose W).1.eigenvalues i) =
      ∑ j, f ((posSemidef_conjTranspose_mul_self W).1.eigenvalues j) := by
  have hP := posSemidef_self_mul_conjTranspose W
  have hG := posSemidef_conjTranspose_mul_self W
  have h := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' W Wᴴ)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (W * Wᴴ).charpoly_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Wᴴ * W).charpoly_monic.ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    hP.1.roots_charpoly_eq_eigenvalues, hG.1.roots_charpoly_eq_eigenvalues] at h
  have hs := congrArg (fun s ↦ (Multiset.map (fun z ↦ f (RCLike.re z)) s).sum) h
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton,
    map_zero, hf, smul_zero, zero_add, Multiset.map_map, Function.comp_def,
    RCLike.ofReal_re] at hs
  exact hs

/-- A rectangular Gram factor, a bound for each column norm squared, and a
positive index budget for the Hermitian perturbation suffice. -/
theorem matrix_trace_weight (W : Matrix ι κ 𝕜) {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) {d : κ → ℝ} (hd : ∀ i, ∑ j, ‖W j i‖ ^ 2 ≤ d i)
    {b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < hQ.eigenvalues i).card ≤ b)
    {c : ℝ} (hc : 0 ≤ c) :
    2 * c * RCLike.re (W * Wᴴ + Q).trace - frobeniusSq (W * Wᴴ + Q) ≤
      (∑ i, weight c (d i)) + c ^ 2 * b := by
  have hP := posSemidef_self_mul_conjTranspose W
  have hG := posSemidef_conjTranspose_mul_self W
  have hmix : ∀ i, ∑ j, ‖hG.1.eigenvectorUnitary i j‖ ^ 2 * hG.1.eigenvalues j ≤ d i := by
    intro i
    rw [diagonal_mixture hG.1]
    refine le_trans (le_of_eq ?_) (hd i)
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, ← starRingEnd_apply, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h := spectral_payoff hP.eigenvalues_nonneg hQ.eigenvalues
    (unitary_overlap (star hP.1.eigenvectorUnitary * hQ.eigenvectorUnitary)) hc
  rw [energy_eq_frobenius hP.1 hQ, gram_sum W (weight c) (weight_zero hc)] at h
  rw [Matrix.trace_add, hP.1.trace_eq_sum_eigenvalues, hQ.trace_eq_sum_eigenvalues]
  simp only [map_add, map_sum, RCLike.ofReal_re]
  exact h.trans (add_le_add (diagonal_payoff c (unitary_overlap hG.1.eigenvectorUnitary) hmix)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (sq_nonneg c)))

/-- Finite matrix version. The positive index is bounded by the number
of pairs, and each pair uses two slots of the multiplicity budget. -/
theorem matrix_counts (W : Matrix ι κ 𝕜) {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) {m : κ → ℕ} (hd : ∀ i, ∑ j, ‖W j i‖ ^ 2 ≤ (m i : ℝ))
    {N b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < hQ.eigenvalues i).card ≤ b)
    (hN : (∑ i, m i) + 2 * b ≤ N) {u e : ℝ}
    (hT : (N : ℝ) - u ≤ RCLike.re (W * Wᴴ + Q).trace)
    (hE : 3 * frobeniusSq (W * Wᴴ + Q) ≤ 4 * N + e) :
    (2 * (N : ℝ) + 6 * excess 2 m ≤
      3 * (Finset.univ.filter fun i ↦ m i = 1).card + 12 * u + e) ∧
    (5 * (N : ℝ) + 6 * excess 2 m + 3 * excess 3 m + 3 * b ≤
      6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * (b : ℝ)) + 18 * u + e) :=
  counts_of_weight (fun _ hc ↦ matrix_trace_weight W hQ hd hb hc) hN hT hE

/-- The two-thirds and five-sixths bounds from finite matrix estimates. -/
theorem matrix_ratios (W : Matrix ι κ 𝕜) {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) {m : κ → ℕ} (hd : ∀ i, ∑ j, ‖W j i‖ ^ 2 ≤ (m i : ℝ))
    {N b : ℕ} (hb : (Finset.univ.filter fun i ↦ 0 < hQ.eigenvalues i).card ≤ b)
    (hN : (∑ i, m i) + 2 * b ≤ N)
    (hT : (N : ℝ) ≤ RCLike.re (W * Wᴴ + Q).trace)
    (hE : 3 * frobeniusSq (W * Wᴴ + Q) ≤ 4 * N) :
    2 * N ≤ 3 * (Finset.univ.filter fun i ↦ m i = 1).card ∧
    5 * N ≤ 6 * ((Finset.univ.filter fun i ↦ 0 < m i).card + 2 * b) :=
  ratios_of_weight (fun _ hc ↦ matrix_trace_weight W hQ hd hb hc) hN hT hE

end H1Methods.Multiplicity
