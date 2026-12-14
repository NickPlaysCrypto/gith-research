import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isolating a common zero in a signed series

Group repeated directions into the index set or absorb the weights into
J, K and B. The pointwise input is a cleared identity for each direction,
an exact sum rule and two error bounds. Neither analyticity nor convergence
of the original (uncancelled) count series is used to isolate the zero.
-/

namespace H1Methods.CommonZero

open Filter Topology

variable {ι : Type*} {F z : ℂ} {A B J K : ι → ℂ}

noncomputable def theta (z : ℂ) (K : ι → ℂ) : ℂ :=
  1 - 4*z + 2*z^2 + z * ∑' i, K i

/-- Division costs at most the reciprocal of the uniform lower bound. -/
theorem quotient {a b : ℝ} (ha : 0 < a) (hA : ∀ i, ‖A i - 1‖ ≤ 1 - a)
    (hs : Summable (fun i => ‖B i‖)) (hb : ∑' i, ‖B i‖ ≤ b) :
    (∀ i, A i ≠ 0) ∧ Summable (fun i => B i / A i) ∧ ‖∑' i, B i / A i‖ ≤ b/a := by
  have lower (i) : a ≤ ‖A i‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (A i)
    rw [norm_one, norm_sub_rev] at h
    linarith [hA i]
  have point (i) : ‖B i / A i‖ ≤ ‖B i‖ / a := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ha (lower i)
  have hq := Summable.of_nonneg_of_le (fun i => norm_nonneg _) point (hs.div_const a)
  refine ⟨fun i => norm_pos_iff.mp (ha.trans_le (lower i)), hq.of_norm, ?_⟩
  refine (norm_tsum_le_tsum_norm hq).trans ((hq.tsum_le_tsum point (hs.div_const a)).trans ?_)
  rw [(hs.hasSum.div_const a).tsum_eq]
  exact div_le_div_of_nonneg_right hb ha.le

/-- A shared factor survives summation over arbitrarily many signed observations. -/
theorem factor (hF : F ≠ 0) (hJ : HasSum J (4 - F - 2/F))
    (hA : ∀ i, A i ≠ 0) (hB : Summable (fun i => B i / A i))
    (hK : ∀ i, (K i - J i) * A i = (1 - F*z) * B i) :
    Summable K ∧ theta z K = (1 - F*z) * (1 + z * ((∑' i, B i / A i) - 2/F)) := by
  have hk : K = fun i => J i + (1 - F*z) * (B i / A i) := by
    funext i
    rw [mul_div_assoc', add_comm, ← sub_eq_iff_eq_add, eq_div_iff (hA i)]
    exact hK i
  have h := hJ.add (hB.hasSum.mul_left (1 - F*z))
  rw [hk]
  refine ⟨h.summable, ?_⟩
  unfold theta
  rw [h.tsum_eq]
  field_simp
  ring

/-- A relative error on a cofactor yields an absolute residual, including at the root. -/
theorem residual {u v : ℂ} {e : ℝ} (h : ‖v - 1‖ ≤ e) :
    (1 - e) * ‖u‖ ≤ ‖u*v‖ := by
  have hv := norm_sub_norm_le (1 : ℂ) v
  rw [norm_one, norm_sub_rev] at hv
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- The two error budgets used for the honeycomb equation. -/
def Controlled (F z : ℂ) (J A B K : ι → ℂ) : Prop :=
  HasSum J (4 - F - 2/F) ∧
  (∀ i, ‖A i - 1‖ ≤ 23/100) ∧
  Summable (fun i => ‖B i‖) ∧ (∑' i, ‖B i‖) ≤ 429/250 ∧
  ∀ i, (K i - J i) * A i = (1 - F*z) * B i

theorem isolate (hF : 16/5 < ‖F‖) (hz : ‖z‖ ≤ 5/16)
    (h : Controlled F z J A B K) :
    Summable K ∧ ‖1 - F*z‖ ≤ 896/97 * ‖theta z K‖ ∧
    (theta z K = 0 ↔ z = 1/F) := by
  obtain ⟨hJ, ha, hs, hb, hk⟩ := h
  have hF' : F ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨hn, hq, he⟩ := quotient (A := A) (a := 77/100) (by norm_num)
    (fun i => by linarith [ha i]) hs hb
  obtain ⟨hc, hf⟩ := factor hF' hJ hn hq hk
  let S := ∑' i, B i / A i
  have h2 : ‖(2:ℂ) / F‖ ≤ 5/8 := by
    rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num, div_le_iff₀ (by linarith : 0 < ‖F‖)]
    linarith
  have he' : ‖1 + z * (S - 2/F) - 1‖ ≤ 799/896 := by
    rw [add_sub_cancel_left, norm_mul]
    refine (mul_le_mul hz ((norm_sub_le _ _).trans (add_le_add he h2))
      (norm_nonneg _) (by norm_num)).trans ?_
    norm_num
  have hr := residual (u := 1 - F*z) he'
  rw [hf]
  change Summable K ∧ ‖1 - F*z‖ ≤ 896/97 * ‖(1 - F*z) * (1 + z * (S - 2/F))‖ ∧ _
  refine ⟨hc, by linarith, ?_, ?_⟩
  · intro ht
    change (1 - F*z) * (1 + z * (S - 2/F)) = 0 at ht
    rw [ht, norm_zero] at hr
    have h0 : 1 - F*z = 0 := norm_le_zero_iff.mp (by linarith)
    rw [eq_div_iff hF', mul_comm]
    exact (sub_eq_zero.mp h0).symm
  · rintro rfl
    simp [hF']

/-- The common root lies strictly inside the test disk. -/
theorem interior (hF : 16/5 < ‖F‖) : ‖1/F‖ < 5/16 := by
  rw [norm_div, norm_one, div_lt_iff₀ (by linarith : 0 < ‖F‖)]
  linarith

theorem unique_zero {U V W : ℂ → ι → ℂ} (hF : 16/5 < ‖F‖)
    (h : ∀ z, ‖z‖ ≤ 5/16 → Controlled F z J (U z) (V z) (W z)) :
    ∃! z : ℂ, ‖z‖ ≤ 5/16 ∧ theta z (W z) = 0 := by
  have hq := (interior hF).le
  refine ⟨1/F, ⟨hq, (isolate hF hq (h _ hq)).2.2.mpr rfl⟩, ?_⟩
  rintro z ⟨hz, ht⟩
  exact (isolate hF hz (h z hz)).2.2.mp ht

/-- Direct error in z, allowing a separately bounded truncation or evaluation error. -/
theorem approximate {t : ℂ} {ε : ℝ} (hF : 16/5 < ‖F‖) (hz : ‖z‖ ≤ 5/16)
    (h : Controlled F z J A B K) (he : ‖theta z K - t‖ ≤ ε) :
    ‖z - 1/F‖ ≤ 280/97 * (‖t‖ + ε) := by
  have hn : F ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm : ‖F‖ * ‖z - 1/F‖ = ‖1 - F*z‖ := by
    rw [← norm_mul, mul_sub, mul_one_div_cancel hn, norm_sub_rev]
  have ht := norm_sub_norm_le (theta z K) t
  have hl := mul_le_mul_of_nonneg_right hF.le (norm_nonneg (z - 1/F))
  linarith [(isolate hF hz h).2.1]

/-- Simplicity only needs a derivative of the sum at the root.
There is no need to differentiate the infinite family term by term. -/
theorem derivative_lower {U V W : ℂ → ι → ℂ} {d : ℂ} (hF : 16/5 < ‖F‖)
    (h : ∀ z, ‖z‖ ≤ 5/16 → Controlled F z J (U z) (V z) (W z))
    (hd : HasDerivAt (fun z => theta z (W z)) d (1/F)) :
    97/280 ≤ ‖d‖ := by
  have hq := interior hF
  have ht := (isolate hF hq.le (h _ hq.le)).2.2.mpr rfl
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd).norm
  have hdisk : ∀ᶠ z in 𝓝[≠] (1/F), ‖z‖ < 5/16 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_lt continuous_norm continuous_const |>.mem_nhds hq)
  filter_upwards [hdisk, self_mem_nhdsWithin] with z hz hne
  change z ≠ 1/F at hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_field, ht, sub_zero, norm_div, le_div_iff₀ hpos]
  have ha := approximate (t := theta z (W z)) (ε := 0) hF hz.le (h z hz.le) (by simp)
  linarith

end H1Methods.CommonZero
