import DimerTransfer.Sections

/-! Certificate arithmetic over the reals. The hypotheses on the computed
entries are explicit. No compiler, floating-point hardware or witness file
is trusted as a Lean proof. -/
noncomputable section
open Finset
namespace DimerTransfer

def unitRoundoff : ℝ := 1 / 2^53
def allowance : ℝ := 1 / 2^41

/-- The control absorbs signed cancellation. The product inequality on
(1-u)(1+u) gives the geometric bound without expanding a 2048th power. -/
lemma control_bound {u d e : ℝ} {n : ℕ} (hu : 0 < 1-u) (hu' : 0 ≤ 1+u)
    (hd : 0 < d) (he : 0 ≤ e) (hb : d ≤ (1-u)^n) (h₂ : 1 - d < d * (e * d)) :
    ((1+u)^n-1) / (1-u)^n < e := by
  have h₁ : d*(1+u)^n ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hu' _)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hu.le hu') (by nlinarith [sq_nonneg u])
  rw [div_lt_iff₀ (pow_pos hu _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hb he)
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [h₁, h₂]

theorem cancellation :
    ((1+unitRoundoff)^2048-1) / (1-unitRoundoff)^2048 < allowance := by
  apply control_bound (d := 1 - 2048*unitRoundoff)
  · norm_num [unitRoundoff]
  · norm_num [unitRoundoff]
  · norm_num [unitRoundoff]
  · norm_num [allowance]
  · have h := one_add_mul_le_pow (a := -unitRoundoff) (by norm_num [unitRoundoff]) 2048
    norm_num only [Nat.cast_ofNat] at h
    simpa only [sub_eq_add_neg, mul_neg] using h
  · norm_num [unitRoundoff, allowance]

variable {ι : Type*} [Fintype ι]

/-- A rounded lower enclosure for the image together with the inward
coordinate comparison used by both upper certificates. -/
def UpperCheck (K : ι → ι → ℝ) (depth : ℕ) (q : ℝ) : Prop :=
  ∃ (v y : ι → ℝ) (gain : ℝ), (∀ i, 0 < v i) ∧
    gain ≤ q * (1-unitRoundoff)^depth ∧
    (∀ i, (1-unitRoundoff)^depth * op K v i ≤ y i) ∧ ∀ i, y i ≤ gain * v i

theorem upper_checked {K : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    {q : ℝ} (hq : 0 ≤ q) {depth : ℕ} (h : UpperCheck K depth q) (n : ℕ) :
    periodic K n ≤ Fintype.card ι * q^n := by
  obtain ⟨v,y,g,hv,hg,hy,hc⟩ := h
  apply upper_trace hk hv hq _ n
  intro i
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < 1-unitRoundoff by norm_num [unitRoundoff]) depth)
  rw [mul_left_comm _ q, ← mul_assoc q]
  exact ((hy i).trans (hc i)).trans (mul_le_mul_of_nonneg_right hg (hv i).le)

structure Entry where
  center : ℝ
  control : ℝ
  inner : ℝ
  outerBound : ℝ
  err : ℝ
  low : inner ≤ |center|
  high : |center| ≤ outerBound
  up : allowance * control ≤ err

def encloses (b : Entry) (x : ℝ) : Prop := |x-b.center| ≤ allowance * b.control
def lowerSq (b : Entry) : ℝ := max 0 (b.inner-b.err) ^ 2
def upperSq (b : Entry) : ℝ := (b.outerBound+b.err) ^ 2

theorem squares {b : Entry} {x : ℝ} (h : encloses b x) :
    lowerSq b ≤ x^2 ∧ x^2 ≤ upperSq b := by
  have he := le_trans h b.up
  have hab := abs_le.mp ((abs_abs_sub_abs_le_abs_sub x b.center).trans he)
  constructor
  · rw [lowerSq, sq_le_sq, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (by linarith only [b.low, hab.1])
  · rw [upperSq, sq_le_sq]
    exact le_trans (by linarith only [b.high, hab.2]) (le_abs_self _)

abbrev Col := Fin 72
abbrev Trial := Col → Masks 4 → ℝ
abbrev Table := Col → Col → Entry

def measures (B : Table) (U V : Trial) : Prop := ∀ a b, encloses (B a b) (dot (U a) (V b))
def lowSum (B : Table) : ℝ := ∑ a, ∑ b, lowerSq (B a b)
def highSum (B : Table) : ℝ := ∑ a, ∑ b, upperSq (B a b)

theorem interval_sum {B : Table} {U V : Trial} (h : measures B U V) :
    lowSum B ≤ cross U V ∧ cross U V ≤ highSum B := by
  constructor
  · exact sum_le_sum fun a _ => sum_le_sum fun b _ => (squares (h a b)).1
  · exact sum_le_sum fun a _ => sum_le_sum fun b _ => (squares (h a b)).2

def lowNumerator (B : Face → Face → Table) : ℝ :=
  ∑ s, ∑ t, seamWeight s * seamWeight t * lowSum (B s t)

def LowerCheck : Prop :=
  ∃ (U : Trial) (D : Table) (B : Face → Face → Table),
    measures D U U ∧
    (∀ s t, measures (B s t) (imageCols halfK U s) (imageCols halfK U t)) ∧
    0 < highSum D ∧ p8^2 * highSum D ≤ lowNumerator B

/-- Even positivity of the exact trial norm follows from successful
outward-rounded comparisons, despite the denominator being rounded up. -/
theorem lower_checked (h : LowerCheck) (n : ℕ) : p8^(2*n) ≤ periodic eight (2*n) := by
  obtain ⟨U,D,B,hd,hb,hpos,hcert⟩ := h
  have hnum : lowNumerator B ≤ numerator seamWeight halfK U := by
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (interval_sum (hb s t)).1
      (mul_pos (seam_pos s) (seam_pos t)).le
  have hs := hcert.trans hnum
  have hU : 0 < cross U U := by
    rw [← trial_dot]
    apply lt_of_le_of_ne (dot_nonneg _)
    intro hz
    have he := (mul_pos (pow_pos p_pos 2) hpos).trans_le hs
    rw [← second_moment] at he
    simp [op, dot, dot_zero _ hz.symm] at he
  exact reflected_trace seamWeight half_symm U hU
    ((mul_le_mul_of_nonneg_left (interval_sum hd).2 (sq_nonneg _)).trans hs) n

end DimerTransfer
