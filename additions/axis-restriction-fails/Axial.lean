import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace ChannelAudit
noncomputable section
set_option maxHeartbeats 1800000

/- For the width-two refresh, the mixture is 19/20 at U=0, 1/20 at U=99/100.
Use the squared radius V. This counterexample quantifies over every axial input. -/
def hMix (V : ℝ) := 19/20 + 5/(100-99*V)
def jMix (V : ℝ) := (19/20 + 1/(20*(100-99*V)))/(1-V)
def coh2 : ℝ := (3+2*Real.sqrt 2)/16

theorem coh_interval : 36/100 < coh2 ∧ coh2 < 37/100 := by
  have a := Real.sqrt_nonneg 2
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold coh2
  constructor <;> nlinarith

theorem axial (z : ℝ) (lo : -1 < z) (hi : z < 1) :
    coh2 * hMix (((1+z)/2)^2) < hMix (z^2)/2 ∧
    (1-z^2)/4 ≤ (1-((1+z)/2)^2)/2 := by
  have h1 : 0 < 100-99*z^2 := by nlinarith
  have h2 : 0 < 100-99*((1+z)/2)^2 := by nlinarith
  have h3 : 0 < hMix (((1+z)/2)^2) := by unfold hMix; positivity
  refine ⟨lt_trans (mul_lt_mul_of_pos_right coh_interval.2 h3) ?_, by nlinarith [sq_nonneg (1-z)]⟩
  rcases le_total z 0 with zn|zp
  · have hm : hMix (((1+z)/2)^2) ≤ 19/20+5/75 := by
      unfold hMix
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) (by nlinarith))
    have hp : 19/20 ≤ hMix (z^2) := by
      unfold hMix
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have h4 : 0 < 100*(2:ℝ)^2-99*(1+z)^2 := by nlinarith
  have coeff : 0 ≤ 6188*z^2 - 632212*(1-z)*z + 18280947*(1-z)^2 := by
    nlinarith only [sq_nonneg (12376*z-632212*(1-z)),sq_nonneg (1-z)]
  have rest : 0 < 23958200*(1-z)^3*z+7459700*(1-z)^4 := by
    have combo : 0 < 23958200*z + 7459700*(1-z) := by linarith
    nlinarith only [mul_pos (pow_pos (sub_pos.mpr hi) 3) combo]
  unfold hMix
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg z) coeff, rest]

theorem off_axis :
    let V := (1/10 : ℝ)^2+(39/40 : ℝ)^2
    let V' := coh2/100+(79/80 : ℝ)^2
    (51206/100000)*(10*hMix V+(3/10-39/40)^2*jMix V) <
    (9*coh2+1/4)*hMix V'+(3/10*coh2-79/160)^2*jMix V' := by
  let c := coh2
  let a : ℝ := 3642766/10000000
  let b : ℝ := 3642767/10000000
  let W := fun x : ℝ => x/100+(79/80 : ℝ)^2
  have B : a < c ∧ c < b := by
    unfold c a b coh2
    have h1 := Real.sqrt_nonneg 2
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    constructor <;> nlinarith
  have lo : W a < W c := by
    exact add_lt_add_left (div_lt_div_of_pos_right B.1 (by norm_num : (0:ℝ)<100)) _
  have hi : W c < 1 := by unfold W; unfold b at B; linarith [B.2]
  have f : 0 < 100-99*W c := by linarith
  have h1 : hMix (W a) ≤ hMix (W c) := by
    unfold hMix
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) f (by linarith))
  have h2 : jMix (W a) ≤ jMix (W c) := by
    have h3 : 0 < 20*(100-99*W c) := by positivity
    unfold jMix
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) h3 (by linarith))
  have h4 : (3/10*b-79/160)^2 ≤ (3/10*c-79/160)^2 := by
    unfold b at *
    nlinarith [B.2]
  dsimp only
  apply lt_of_lt_of_le _ (add_le_add
    (mul_le_mul (show 9*a+1/4 ≤ 9*c+1/4 from add_le_add (mul_le_mul_of_nonneg_left B.1.le (by norm_num)) le_rfl) h1
      (by norm_num [hMix,W,a]) (by unfold a at B; linarith [B.1]))
    (mul_le_mul h4 h2 (by norm_num [jMix,W,a]) (sq_nonneg _)))
  norm_num [hMix,jMix,W,a,b]


end
end ChannelAudit
