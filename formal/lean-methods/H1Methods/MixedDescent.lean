import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite counting inequalities for mixed descent and parity arguments.

The model for the first chain is Alpöge–Bhargava–Shnidman, arXiv:2011.01186,
proof of Theorem 1. The parity and localization bounds follow arXiv:2210.10730,
§7. All arithmetic and all estimates on the family are inputs. In particular
an asymptotic mean of three need not give a finite upper bound of three.
-/

namespace H1Methods.MixedDescent

/-- Count both signs and the unused zero class. The injection must distinguish
all objects and all signs at once. -/
theorem signed_count {D C : Type*} [Fintype D] [Fintype C] {r : ℕ}
    (f : D × Bool → C) (hf : Function.Injective f)
    (z : C) (hz : ∀ x, f x ≠ z) (hslots : Fintype.card C ≤ 3 ^ r) :
    1 + 2 * Fintype.card D ≤ 3 ^ r := by
  have h : ¬Function.Surjective f := by
    intro hs
    obtain ⟨x, hx⟩ := hs z
    exact hz x hx
  have hlt := Fintype.card_lt_of_injective_not_surjective f hf h
  rw [Fintype.card_prod, Fintype.card_bool] at hlt
  omega

/-- Translate a rank bound between arbitrary bases larger than one. -/
theorem rank_change {p q x : ℝ} (hp : 1 < p) (hq : 1 < q) (r : ℕ)
    (hx : 0 ≤ x) (hcount : x ≤ q ^ r) :
    x ^ Real.logb q p ≤ p ^ r := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine (Real.rpow_le_rpow hx hcount (Real.logb_pos hq hp).le).trans_eq ?_
  rw [← Real.rpow_natCast_mul hq0.le, mul_comm (r : ℝ), Real.rpow_mul_natCast hq0.le,
    Real.rpow_logb hq0 hq.ne' (zero_lt_one.trans hp)]

/-- The rank need not be known, as long as it is the same on both sides. -/
theorem rank_switch {m r : ℕ} (hcount : 1 + 2 * m ≤ 3 ^ r) :
    (1 + 2 * (m : ℝ)) ^ (Real.log 2 / Real.log 3) ≤ (2 : ℝ) ^ r := by
  exact rank_change (p := 2) (q := 3) (by norm_num) (by norm_num) r
    (by positivity) (by exact_mod_cast hcount)

/-- Interpolate between zero and the cap. The chord is a lower bound
for the cost, unlike the upper bound from Jensen’s inequality. -/
theorem capped_chord {a m M k : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hk : 0 ≤ k) (hM : 0 < M) (hm : 0 ≤ m) (hcap : m ≤ M) :
    1 + m / M * ((1 + k * M) ^ a - 1) ≤ (1 + k * m) ^ a := by
  have ht : 0 ≤ m / M := div_nonneg hm hM.le
  have hu : 0 ≤ 1 - m / M := sub_nonneg.mpr ((div_le_one hM).mpr hcap)
  have h := (Real.concaveOn_rpow ha ha').2
    (show (1 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    (show (1 + k * M : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
    hu ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have hx : (1 - m / M) * 1 + m / M * (1 + k * M) = 1 + k * m := by
    calc
      _ = 1 + k * (m / M * M) := by ring
      _ = 1 + k * m := by rw [div_mul_cancel₀ m hM.ne']
  rw [hx] at h
  linarith only [h]

variable {ι : Type*} {s t : Finset ι}

/-- Passing to eligible indices can only decrease total excess over one
when every omitted index contributes at least one. -/
theorem excess_subset (w : ι → ℝ) (hsub : t ⊆ s)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i) :
    (∑ i ∈ t, w i) - t.card ≤ (∑ i ∈ s, w i) - s.card := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ w i - 1)
    hsub (fun i hi ho ↦ sub_nonneg.mpr (hbase i hi ho))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Nat.smul_one_eq_cast] using h

/-- Finite full-family budget μ and inverse density bound ρ.
They can include finite-sample error margins. -/
theorem eligible_excess (w : ι → ℝ) {μ ρ : ℝ} (hsub : t ⊆ s)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i) (hμ : 1 ≤ μ)
    (havg : ∑ i ∈ s, w i ≤ μ * s.card)
    (hdens : (s.card : ℝ) ≤ ρ * t.card) :
    (∑ i ∈ t, w i) - t.card ≤ (μ - 1) * ρ * t.card := by
  refine (excess_subset w hsub hbase).trans ?_
  rw [mul_assoc]
  exact (show (∑ i ∈ s, w i) - s.card ≤ (μ - 1) * s.card by linarith only [havg]).trans
    (mul_le_mul_of_nonneg_left hdens (sub_nonneg.mpr hμ))

/-- The finite mean on at least half the family is at most five if the
full mean is at most three and every omitted object has weight at least one. -/
theorem eligible_mean_le (w : ι → ℝ) (hsub : t ⊆ s) (ht : t.Nonempty)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i)
    (havg : ∑ i ∈ s, w i ≤ 3 * s.card) (hdens : s.card ≤ 2 * t.card) :
    (∑ i ∈ t, w i) / t.card ≤ 5 := by
  have h := eligible_excess w (μ := 3) (ρ := 2) hsub hbase (by norm_num)
    havg (by exact_mod_cast hdens)
  have hpos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  rw [div_le_iff₀ hpos]
  linarith only [h]

/-- The product form avoids division by the sample size. It applies to empty
samples and can be fed directly to a separate asymptotic estimate. -/
theorem fraction_sum_le_excess (t : Finset ι) (m : ι → ℝ) (r : ι → ℕ) (w : ι → ℝ)
    {p q k M : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hk : 0 ≤ k) (hM : 0 < M)
    (hcap : ∀ i ∈ t, 0 ≤ m i ∧ m i ≤ M)
    (hcount : ∀ i ∈ t, 1 + k * m i ≤ q ^ r i)
    (hbudget : ∀ i ∈ t, p ^ r i ≤ w i) :
    (∑ i ∈ t, m i / M) * ((1 + k * M) ^ Real.logb q p - 1) ≤
      (∑ i ∈ t, w i) - t.card := by
  have hq := hp.trans_le hpq
  have ha := Real.logb_pos hq hp
  have ha' : Real.logb q p ≤ 1 :=
    (Real.logb_le_iff_le_rpow hq (zero_lt_one.trans hp)).mpr (by simpa using hpq)
  rw [Finset.sum_mul, ← Nat.smul_one_eq_cast, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨hm, hm'⟩ := hcap i hi
  have h := capped_chord ha.le ha' hk hM hm hm'
  have hpow := rank_change hp hq (r i) (by positivity) (hcount i hi)
  linarith only [h, hpow, hbudget i hi]

/-- With multiplicity cost k and two rank bases p ≤ q, bound the average
fraction of the cap used by the eligible indices. -/
theorem fraction_mean_le (m : ι → ℝ) (r : ι → ℕ) (w : ι → ℝ)
    {p q k M μ ρ : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hk : 0 < k) (hM : 0 < M)
    (hsub : t ⊆ s) (ht : t.Nonempty)
    (hcap : ∀ i ∈ t, 0 ≤ m i ∧ m i ≤ M)
    (hcount : ∀ i ∈ t, 1 + k * m i ≤ q ^ r i)
    (hbudget : ∀ i ∈ t, p ^ r i ≤ w i)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i) (hμ : 1 ≤ μ)
    (havg : ∑ i ∈ s, w i ≤ μ * s.card)
    (hdens : (s.card : ℝ) ≤ ρ * t.card) :
    (∑ i ∈ t, m i / M) / t.card ≤
      (μ - 1) * ρ / ((1 + k * M) ^ Real.logb q p - 1) := by
  have hpos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hden : 0 < (1 + k * M) ^ Real.logb q p - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right _ (mul_pos hk hM))
      (Real.logb_pos (hp.trans_le hpq) hp))
  rw [div_le_div_iff₀ hpos hden]
  exact (fraction_sum_le_excess t m r w hp hpq hk.le hM hcap hcount hbudget).trans
    (eligible_excess w hsub hbase hμ havg hdens)

/-- Finite form of the mixed 3-descent and 2-Selmer argument. Here s is the
whole family, t the eligible subfamily, m the multiplicity at each index,
r the common rank and w the 2-Selmer size. -/
theorem mixed_descent (m r w : ι → ℕ) {M : ℕ} (hM : 0 < M)
    (hsub : t ⊆ s) (ht : t.Nonempty)
    (hcap : ∀ i ∈ t, m i ≤ M)
    (hcount : ∀ i ∈ t, 1 + 2 * m i ≤ 3 ^ r i)
    (hbudget : ∀ i ∈ t, 2 ^ r i ≤ w i)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i)
    (havg : ∑ i ∈ s, w i ≤ 3 * s.card) (hdens : s.card ≤ 2 * t.card) :
    (∑ i ∈ t, (m i : ℝ) / M) / t.card ≤
      4 / ((1 + 2 * (M : ℝ)) ^ (Real.log 2 / Real.log 3) - 1) := by
  have h := fraction_mean_le (fun i ↦ (m i : ℝ)) r (fun i ↦ (w i : ℝ))
    (p := 2) (q := 3) (k := 2) (M := M) (μ := 3) (ρ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hM) hsub ht
    (fun i hi ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast hcap i hi⟩)
    (fun i hi ↦ by exact_mod_cast hcount i hi)
    (fun i hi ↦ by exact_mod_cast hbudget i hi)
    (fun i hi ho ↦ by exact_mod_cast hbase i hi ho)
    (by norm_num) (by exact_mod_cast havg) (by exact_mod_cast hdens)
  rw [show ((3 : ℝ) - 1) * 2 = 4 by norm_num] at h
  exact h

/-! ## Parity strata and localization -/

/-- A two-step gap in an integer exponent forces a lower bound on the
number of occurrences of its minimum. This form accepts any moment budget. -/
theorem power_gap_count (s : Finset ι) (d : ι → ℕ) (k : ℕ)
    (hgap : ∀ i ∈ s, d i = k ∨ k + 2 ≤ d i) :
    2 ^ (k + 2) * s.card ≤ (∑ i ∈ s, 2 ^ d i) +
      3 * 2 ^ k * (s.filter fun i ↦ d i = k).card := by
  have h : ∀ i ∈ s, 2 ^ (k + 2) ≤ 2 ^ d i +
      3 * 2 ^ k * (if d i = k then 1 else 0 : ℕ) := by
    intro i hi
    rcases hgap i hi with he | hle
    · rw [he, if_pos rfl, pow_add]
      omega
    · exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hle).trans (Nat.le_add_right _ _)
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul, mul_comm s.card, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum

/-- In an even stratum of mean at most three, at least one third
of the dimensions vanish. -/
theorem even_stratum (s : Finset ι) (d : ι → ℕ)
    (heven : ∀ i ∈ s, Even (d i)) (havg : ∑ i ∈ s, 2 ^ d i ≤ 3 * s.card) :
    s.card ≤ 3 * (s.filter fun i ↦ d i = 0).card := by
  have h := power_gap_count s d 0 fun i hi ↦ by
    have := Nat.even_iff.mp (heven i hi)
    omega
  norm_num at h
  omega

/-- In an odd stratum of mean at most three, at least five sixths
of the dimensions equal one. -/
theorem odd_stratum (s : Finset ι) (d : ι → ℕ)
    (hodd : ∀ i ∈ s, Odd (d i)) (havg : ∑ i ∈ s, 2 ^ d i ≤ 3 * s.card) :
    5 * s.card ≤ 6 * (s.filter fun i ↦ d i = 1).card := by
  have h := power_gap_count s d 1 fun i hi ↦ by
    have := Nat.odd_iff.mp (hodd i hi)
    omega
  norm_num at h
  omega

/-- Finite analogue of the one-sixth and five-twelfths conclusions.
Each stratum has its own mean hypothesis. -/
theorem balanced_parity (d : ι → ℕ) {even odd : Finset ι}
    (he : even ⊆ s) (ho : odd ⊆ s)
    (hehalf : s.card ≤ 2 * even.card) (hohalf : s.card ≤ 2 * odd.card)
    (heven : ∀ i ∈ even, Even (d i)) (hodd : ∀ i ∈ odd, Odd (d i))
    (heavg : ∑ i ∈ even, 2 ^ d i ≤ 3 * even.card)
    (hoavg : ∑ i ∈ odd, 2 ^ d i ≤ 3 * odd.card) :
    s.card ≤ 6 * (s.filter fun i ↦ d i = 0).card ∧
    5 * s.card ≤ 12 * (s.filter fun i ↦ d i = 1).card := by
  have h0 := even_stratum even d heven heavg
  have h1 := odd_stratum odd d hodd hoavg
  have h0' := Finset.card_le_card (Finset.filter_subset_filter (fun i ↦ d i = 0) he)
  have h1' := Finset.card_le_card (Finset.filter_subset_filter (fun i ↦ d i = 1) ho)
  omega

/-- Count live classes before counting curves. Each live class is charged
twice because at most half of the classes in a fiber can be live. Each
dimension-one fiber with no live class still contributes two to the sum. -/
theorem localization_failures (s : Finset ι) (d live : ι → ℕ)
    (hhalf : ∀ i ∈ s, 2 * live i ≤ 2 ^ d i) :
    2 * (s.filter fun i ↦ d i = 1 ∧ live i = 0).card + 2 * (∑ i ∈ s, live i) ≤
      ∑ i ∈ s, 2 ^ d i := by
  have h : ∀ i ∈ s, 2 * (if d i = 1 ∧ live i = 0 then 1 else 0 : ℕ) +
      2 * live i ≤ 2 ^ d i := by
    intro i hi
    split
    · next h => simp [h.1, h.2]
    · simpa using hhalf i hi
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole,
    Nat.cast_id] at hsum
  exact hsum

/-- A joint bound retaining both measured totals. The proof uses no
independence between the localization test and the dimension. -/
theorem localization_moment (s : Finset ι) (d live : ι → ℕ)
    (hodd : ∀ i ∈ s, Odd (d i)) (hhalf : ∀ i ∈ s, 2 * live i ≤ 2 ^ d i) :
    8 * s.card + 6 * (∑ i ∈ s, live i) ≤ 4 * (∑ i ∈ s, 2 ^ d i) +
      6 * (s.filter fun i ↦ d i = 1 ∧ 0 < live i).card := by
  have hgap := power_gap_count s d 1 fun i hi ↦ by
    have := Nat.odd_iff.mp (hodd i hi)
    omega
  norm_num at hgap
  have hf := localization_failures s d live hhalf
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s.filter fun i ↦ d i = 1) (fun i ↦ live i = 0)
  simp only [Finset.filter_filter, ← ne_eq, ← Nat.pos_iff_ne_zero] at hsplit
  omega

/-- With average size at most three and at least one live class per
index on average, at least one third pass both tests. -/
theorem localized_third (s : Finset ι) (d live : ι → ℕ)
    (hodd : ∀ i ∈ s, Odd (d i)) (hhalf : ∀ i ∈ s, 2 * live i ≤ 2 ^ d i)
    (havg : ∑ i ∈ s, 2 ^ d i ≤ 3 * s.card)
    (hseen : s.card ≤ ∑ i ∈ s, live i) :
    s.card ≤ 3 * (s.filter fun i ↦ d i = 1 ∧ 0 < live i).card := by
  have h := localization_moment s d live hodd hhalf
  omega

/-- To count actual rank-one objects the caller must supply the converse
on this precise finite family. -/
theorem rank_one_count (s : Finset ι) (d live rank : ι → ℕ)
    (hodd : ∀ i ∈ s, Odd (d i)) (hhalf : ∀ i ∈ s, 2 * live i ≤ 2 ^ d i)
    (havg : ∑ i ∈ s, 2 ^ d i ≤ 3 * s.card)
    (hseen : s.card ≤ ∑ i ∈ s, live i)
    (hconverse : ∀ i ∈ s, d i = 1 → 0 < live i → rank i = 1) :
    s.card ≤ 3 * (s.filter fun i ↦ rank i = 1).card := by
  refine (localized_third s d live hodd hhalf havg hseen).trans
    (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_))
  intro i hi
  obtain ⟨hmem, hd, hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hmem, hconverse i hmem hd hl⟩

end H1Methods.MixedDescent
