import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace PhysicsLab.NestedHorizons

theorem strip_integral (w v : ℝ) (hw : 0 < w) :
    (∫ z in (0:ℝ)..1, (-v) / (w + z)^2) = -v / (w*(1+w)) := by
  have hp : ∀ z ∈ Set.uIcc (0:ℝ) 1, 0 < w+z := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun z hz => add_pos_of_pos_of_nonneg hw hz.1
  have hd : ∀ z ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => v/(w+t)) ((-v)/(w+z)^2) z := by
    intro z hz
    have h := (hasDerivAt_const z v).div ((hasDerivAt_id' z).const_add w) (hp z hz).ne'
    simp only [zero_mul, zero_sub, mul_one] at h
    exact h
  have hi : IntervalIntegrable (fun z => (-v)/(w+z)^2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (by fun_prop) (fun z hz => pow_ne_zero 2 (hp z hz).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h1 : 0 < w+1 := by linarith
  have h2 : 0 < 1+w := by linarith
  simp only [add_zero]
  rw [add_comm (1:ℝ) w]
  field_simp
  ring

theorem shell_rate (w : ℝ) (h : 0 < w) :
    let v := -w / (1+w);
    let a := w / (1+w)^3;
    -a/v = -v/(w*(1+w)) ∧ -a/v = 1/(1+w)^2 := by
  dsimp
  have hp : 0 < 1+w := by linarith
  constructor <;> field_simp

theorem strip_rigidity (w v a : ℝ → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, v x < 0)
    (dw : ∀ x, HasDerivAt w (v x) x) (dv : ∀ x, HasDerivAt v (a x) x)
    (balance : ∀ x, -a x / v x = -v x / (w x * (1 + w x))) :
    ∃ k b : ℝ, 0 < k ∧ ∀ x, w x + Real.log (w x) = b - k*x := by
  let F := fun x => v x * (1 + w x) / w x
  have flat : ∀ x, HasDerivAt F 0 x := by
    intro x
    have hp := hw x
    have hn := hv x
    have ho : 0 < 1 + w x := by linarith
    have eq := balance x
    have hm := (div_eq_div_iff hn.ne (mul_ne_zero hp.ne' ho.ne')).mp eq
    have ht := ((dv x).mul ((dw x).const_add 1)).div (dw x) hp.ne'
    have hz : ((a x * (1 + w x) + v x * v x)*w x - v x*(1+w x)*v x) / (w x)^2 = 0 := by
      apply div_eq_zero_iff.mpr
      left
      linear_combination -hm
    simp only [Pi.mul_apply] at ht
    rw [hz] at ht
    exact ht
  have fc := is_const_of_deriv_eq_zero (fun x => (flat x).differentiableAt)
    (fun x => (flat x).deriv)
  have neg : F 0 < 0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hv 0) (add_pos zero_lt_one (hw 0))) (hw 0)
  let G := fun x => w x + Real.log (w x) - F 0 * x
  have step : ∀ x, HasDerivAt G 0 x := by
    intro x
    have hp := hw x
    have ht := ((dw x).add ((dw x).log hp.ne')).sub ((hasDerivAt_id' x).const_mul (F 0))
    have hz : v x + v x / w x - F 0 * 1 = 0 := by
      rw [fc 0 x]
      unfold F
      field_simp
      ring
    rw [hz] at ht
    exact ht
  refine ⟨-F 0, G 0, neg_pos.mpr neg, fun x => ?_⟩
  have hh := is_const_of_deriv_eq_zero (fun z => (step z).differentiableAt)
    (fun z => (step z).deriv) x 0
  change w x + Real.log (w x) - F 0 * x = G 0 at hh
  linarith

end PhysicsLab.NestedHorizons
