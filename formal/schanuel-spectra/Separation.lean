import FixedValues

/-! Removing the linear independence premise by specialization at a rational zero. -/
noncomputable section

namespace Separation

open FixedValues IntermediateField Polynomial Finset

def topP : Fin 5 → ℚ[X]
  | 0 => 1 + C 2*X
  | 1 => 1-X
  | 2 => C 4 + C 3*X
  | 3 => X+C 2
  | 4 => X+X^3+C 2

def botP : Fin 5 → ℚ[X]
  | 0 => C 3 - C 2*X
  | 1 => X
  | 2 => C 4-X
  | 3 => X-C 2
  | 4 => X+X^3-C 2

def zeroAt : Fin 5 → ℚ := ![-1/2, 1, -4/3, -2, -1]
def poleAt : Fin 5 → ℚ := ![3/2, 0, 4, 2, 1]

theorem ker_eq (i : Fin 5) (x : ℂ) :
    kernel i x = aeval x (topP i) / aeval x (botP i) := by
  fin_cases i <;> simp [kernel, topP, botP]

theorem zero_data (i : Fin 5) :
    aeval (zeroAt i : ℂ) (topP i) = 0 ∧ aeval (zeroAt i : ℂ) (botP i) ≠ 0 := by
  fin_cases i <;> norm_num [topP, botP, zeroAt]

theorem linear_data (j : Fin 5) (hj : j < 4) (x : ℂ)
    (h : aeval x (topP j) = 0 ∨ aeval x (botP j) = 0) :
    x = (zeroAt j : ℂ) ∨ x = (poleAt j : ℂ) := by
  fin_cases j
  case «4» => exact ((by decide : ¬ (4 : Fin 5) < 4) hj).elim
  all_goals norm_num [topP, botP, zeroAt, poleAt] at h ⊢
  all_goals rcases h with h | h
  all_goals
    first
    | (left; linear_combination h)
    | (right; linear_combination h)
    | (left; linear_combination h / 2)
    | (right; linear_combination -h / 2)
    | (left; linear_combination h / 3)
    | (right; linear_combination -h)
    | (left; linear_combination -h)

/-- A rational linear combination of independent arguments cannot equal
a nonzero rational constant. Evaluate the same polynomial at zero. -/
theorem no_shift {n : ℕ} {x : Fin n → ℂ} (hi : AlgebraicIndependent ℚ x)
    (s : Finset (Fin n)) (c : Fin n → ℚ) {a : ℚ}
    (h : (∑ j ∈ s, (c j : ℂ) * x j) = (a : ℂ)) : (a : ℂ) = 0 := by
  let p : MvPolynomial (Fin n) ℚ := ∑ j ∈ s, MvPolynomial.C (c j) * MvPolynomial.X j
  have he : MvPolynomial.aeval x p = MvPolynomial.aeval x (MvPolynomial.C a) := by
    simpa [p] using h
  have h0 := congrArg (MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ)))
    (algebraicIndependent_iff_injective_aeval.mp hi he)
  simpa [p] using h0.symm

theorem common_den {n : ℕ} (c : Fin n → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ j, ∃ k : ℤ, (N : ℂ) * (c j : ℂ) = k := by
  refine ⟨∏ j, (c j).den, prod_pos (fun j _ => (c j).den_pos), ?_⟩
  intro j
  obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun i => (c i).den) (mem_univ j)
  refine ⟨m * (c j).num, ?_⟩
  have he : ((c j).den : ℂ) * (c j : ℂ) = (c j).num := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) (Rat.den_mul_eq_num (c j))
  rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (m : ℂ), mul_assoc, he]

/-- Transfer a polynomial identity from a transcendental argument to
the preimage of the target zero in an affine change of coordinate. -/
theorem specialize_zero (E : IntermediateField ℚ ℂ) {x y b D : ℂ} (hx : Transcendental E x)
    (hb : b ∈ E) (hD : D ∈ E) (hDn : D ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hxy : y = (q : ℂ) * x + b) (i : Fin 5) {A B : ℚ[X]} {m N : ℕ} (hn : 0 < N)
    (h : (aeval y (topP i))^N * (aeval x B)^m =
      D * (aeval y (botP i))^N * (aeval x A)^m) :
    aeval (((zeroAt i : ℂ) - b) / q) A = 0 := by
  let liftP := fun p : ℚ[X] => p.map (algebraMap ℚ E)
  let W : E[X] := C (q : E) * X + C (⟨b, hb⟩ : E)
  let R := fun p : ℚ[X] => (liftP p).comp W
  have ev (z : ℂ) (p : ℚ[X]) : aeval z (liftP p) = aeval z p := aeval_map_algebraMap E _ _
  have evR (z : ℂ) (p : ℚ[X]) : aeval z (R p) = aeval ((q : ℂ)*z + b) p := by
    rw [show R p = (liftP p).comp W by rfl, aeval_comp, ev]
    simp [W]
  have hp : R (topP i)^N * liftP B^m =
      C (⟨D, hD⟩ : E) * R (botP i)^N * liftP A^m := by
    apply transcendental_iff_injective.mp hx
    simp only [map_mul, map_pow, evR, ev, ← hxy, aeval_C]
    exact h
  let z := ((zeroAt i : ℂ) - b) / q
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hz : (q : ℂ)*z + b = zeroAt i := by
    dsimp [z]
    rw [mul_div_cancel₀ _ hq', sub_add_cancel]
  have he := congrArg (aeval z) hp
  rw [map_mul, map_pow, evR, hz, (zero_data i).1, zero_pow hn.ne', zero_mul,
    map_mul, map_mul, aeval_C, map_pow, evR, hz, map_pow, ev] at he
  by_contra hne
  exact mul_ne_zero (mul_ne_zero hDn (pow_ne_zero _ (zero_data i).2))
    (pow_ne_zero _ hne) he.symm

theorem cross {i : Fin 5} {x : ℂ} (he : Complex.exp x = kernel i x) :
    Complex.exp x * aeval x (botP i) = aeval x (topP i) := by
  rw [ker_eq] at he
  have hn : aeval x (botP i) ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact Complex.exp_ne_zero x he
  exact (eq_div_iff hn).mp he

theorem forced_endpoint (E : IntermediateField ℚ ℂ) {x y b D : ℂ} (hx : Transcendental E x)
    (hb : b ∈ E) (hD : D ∈ E) (hDn : D ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hxy : y = (q : ℂ) * x + b) {i j : Fin 5} (hj : j < 4)
    (hy : Complex.exp y = kernel i y) (he : Complex.exp x = kernel j x)
    {N : ℕ} (hn : 0 < N) {k : ℤ} (hk : Complex.exp y ^ N = D * Complex.exp x ^ k) :
    ∃ w : ℚ, (w = zeroAt j ∨ w = poleAt j) ∧ ((zeroAt i : ℂ)-b)/q = w := by
  suffices aeval (((zeroAt i : ℂ)-b)/q) (topP j) = 0 ∨
      aeval (((zeroAt i : ℂ)-b)/q) (botP j) = 0 by
    rcases linear_data j hj _ this with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  cases k with
  | ofNat m =>
    left
    apply specialize_zero E hx hb hD hDn hq hxy i (A := topP j) (B := botP j) (m := m) hn
    rw [← cross hy, ← cross he, mul_pow, mul_pow, hk, Int.ofNat_eq_natCast, zpow_natCast]
    ring
  | negSucc m =>
    right
    apply specialize_zero E hx hb hD hDn hq hxy i (A := botP j) (B := topP j) (m := m+1) hn
    rw [← cross hy, ← cross he, mul_pow, mul_pow, hk, zpow_negSucc]
    have hne := pow_ne_zero (m+1) (Complex.exp_ne_zero x)
    field_simp

/-- A rational dependence would force one of two endpoint ratios. -/
theorem exclude_span {n : ℕ} {x : Fin n → ℂ} (hi : AlgebraicIndependent ℚ x)
    (labels : Fin n → Fin 5) (hl : ∀ j, labels j < 4)
    (he : ∀ j, Complex.exp (x j) = kernel (labels j) (x j))
    {y : ℂ} (hn : y ≠ 0) {i : Fin 5} (hy : Complex.exp y = kernel i y)
    (hd : ∀ j, (zeroAt i : ℂ)*x j ≠ (zeroAt (labels j) : ℂ)*y ∧
        (zeroAt i : ℂ)*x j ≠ (poleAt (labels j) : ℂ)*y) :
    y ∉ Submodule.span ℚ (Set.range x) := by
  intro hs
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hs
  simp only [Rat.smul_def] at hc
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    simp [h] at hc
    exact hn hc.symm
  let s := univ.erase j
  let E := adjoin ℚ (x '' (s : Set (Fin n)))
  have htx : Transcendental E (x j) := fun H =>
    hi.transcendental_adjoin (s := (s : Set (Fin n))) (i := j) (by simp [s])
      (isAlgebraic_adjoin_iff.mp H)
  have hmem (l : Fin n) (hl : l ∈ s) : x l ∈ E :=
    subset_adjoin _ _ ⟨l, hl, rfl⟩
  let b := ∑ l ∈ s, (c l : ℂ)*x l
  have hb : b ∈ E := E.sum_mem fun l h => E.mul_mem (by simp) (hmem l h)
  have hxy : y = (c j : ℂ)*x j + b := by
    rw [add_comm, ← hc]
    exact (sum_erase_add univ (fun l => (c l : ℂ)*x l) (mem_univ j)).symm
  obtain ⟨N, hN, hden⟩ := common_den c
  choose k hk using hden
  let D := Complex.exp (N*b)
  have hD : D ∈ E := by
    dsimp [D,b]
    rw [Finset.mul_sum, Complex.exp_sum]
    apply E.prod_mem
    intro l h
    rw [← mul_assoc, hk, Complex.exp_int_mul, he]
    exact E.pow_mem (kernel_mem E (hmem l h) _) _
  have hpow : Complex.exp y ^ N = D * Complex.exp (x j) ^ (k j) := by
    rw [← Complex.exp_nat_mul, hxy, mul_add, ← mul_assoc, hk,
      Complex.exp_add, Complex.exp_int_mul, mul_comm]
  obtain ⟨w, hw, hz⟩ := forced_endpoint E htx hb hD (Complex.exp_ne_zero _) hj hxy
    (hl j) hy (he j) hN hpow
  have hq : (c j : ℂ) ≠ 0 := by exact_mod_cast hj
  have heq := (div_eq_iff hq).mp hz
  have hr : b = ((zeroAt i - w*c j : ℚ) : ℂ) := by
    push_cast
    linear_combination -heq
  have hb0 : b = 0 := hr.trans (no_shift hi s c hr)
  have ht : (zeroAt i : ℂ)*x j = (w : ℂ)*y := by
    rw [hxy, hb0, add_zero]
    rw [hb0, sub_zero] at heq
    rw [heq]
    ring
  rcases hw with rfl | rfl
  · exact (hd j).1 ht
  · exact (hd j).2 ht

/-- Adjoin the kernels in increasing order, so the cubic is always last. -/
theorem independent_prefix (sc : SchanuelStatement) (z : Fin 5 → ℂ)
    (hn : ∀ i, z i ≠ 0) (he : ∀ i, Complex.exp (z i) = kernel i (z i))
    (hd : ∀ i j, j < i → (zeroAt i : ℂ)*z j ≠ (zeroAt j : ℂ)*z i ∧
        (zeroAt i : ℂ)*z j ≠ (poleAt j : ℂ)*z i)
    (n : ℕ) (v : Fin n → Fin 5) (hv : StrictMono v) :
    LinearIndependent ℚ (z ∘ v) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    let u : Fin n → Fin 5 := fun j => v j.castSucc
    let i := v (Fin.last n)
    have hlt (j : Fin n) : u j < i := hv (Fin.castSucc_lt_last j)
    have hu : StrictMono u := fun _ _ h => hv (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hl := ih u hu
    have ha := rational_graph sc (z ∘ u) hl (fun j => by
      change Complex.exp (z (u j)) ∈ _
      rw [he]
      exact kernel_mem _ (subset_adjoin ℚ (Set.range (z ∘ u)) ⟨j, rfl⟩) _)
    have hns := exclude_span ha u (fun j => lt_of_lt_of_le (hlt j) (by omega))
      (fun j => he (u j)) (hn i) (he i) (fun j => hd i _ (hlt j))
    have hv' : (z ∘ v) = (Fin.snoc (z ∘ u) (z i) : Fin (n+1) → ℂ) := by
      funext j
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; rfl
      | cast j => rw [Fin.snoc_castSucc]; rfl
    rw [hv', linearIndependent_finSnoc]
    exact ⟨hl, hns⟩

/-- Bounds are on the exponential arguments, not the unscaled observables. -/
def low : Fin 5 → ℚ := ![93/100, 40/100, 359/100, 239/100, 130/100]
def high : Fin 5 → ℚ := ![94/100, 41/100, 360/100, 240/100, 131/100]

theorem endpoint_check (i j : Fin 5) (h : j < i) (a b : ℝ)
    (ha : (low i : ℝ) < a ∧ a < (high i : ℝ))
    (hb : (low j : ℝ) < b ∧ b < (high j : ℝ)) :
    (zeroAt i : ℝ)*b ≠ (zeroAt j : ℝ)*a ∧ (zeroAt i : ℝ)*b ≠ (poleAt j : ℝ)*a := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ _ ) h) | skip
  all_goals norm_num [low, high, zeroAt, poleAt] at ha hb ⊢
  all_goals constructor <;> intro he <;> linarith

theorem five_from_intervals (sc : SchanuelStatement) (z : Fin 5 → ℂ)
    (he : ∀ i, Complex.exp (z i) = kernel i (z i))
    (hb : ∀ i, (low i : ℝ) < (z i).re ∧ (z i).re < (high i : ℝ)) :
    AlgebraicIndependent ℚ z := by
  apply five_independent sc _ he
  have hn (i : Fin 5) : z i ≠ 0 := by
    have hpos : (0 : ℝ) < low i := by fin_cases i <;> norm_num [low]
    have hp := hpos.trans (hb i).1
    exact fun h => by simp [h] at hp
  have hd (i j : Fin 5) (h : j < i) :
      (zeroAt i : ℂ)*z j ≠ (zeroAt j : ℂ)*z i ∧
      (zeroAt i : ℂ)*z j ≠ (poleAt j : ℂ)*z i := by
    obtain ⟨ha, hb'⟩ := endpoint_check i j h _ _ (hb i) (hb j)
    constructor
    · intro e
      exact ha (by simpa [Complex.mul_re] using congrArg Complex.re e)
    · intro e
      exact hb' (by simpa [Complex.mul_re] using congrArg Complex.re e)
  exact independent_prefix sc z hn he hd 5 id strictMono_id

end Separation
