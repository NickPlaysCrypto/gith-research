import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace PhysicsLab.NestedHorizons

theorem recover_speed (B d D : ℝ → ℝ) (r R : ℝ)
    (above : ∀ x ∈ Set.uIcc r R, 2 < x)
    (speed : ∀ x ∈ Set.uIcc r R, HasDerivAt B (d x) x)
    (defect : ∀ x ∈ Set.uIcc r R, D x = 2*d x - 4*B x/(x*(x-2)))
    (hint : IntervalIntegrable (fun x => D x * x / (2*(x-2))) MeasureTheory.volume r R) :
    B r * r / (r-2) = B R * R / (R-2) - ∫ x in r..R, D x * x / (2*(x-2)) := by
  have step : ∀ x ∈ Set.uIcc r R, HasDerivAt (fun t => B t * t / (t-2))
      (D x * x / (2*(x-2))) x := by
    intro x hx
    have hi := above x hx
    have hp : 0 < x := by linarith
    have hm : 0 < x-2 := by linarith
    have ht := ((speed x hx).mul (hasDerivAt_id' x)).div
      ((hasDerivAt_id' x).sub_const 2) hm.ne'
    simp only [Pi.mul_apply] at ht
    rw [defect x hx]
    convert ht using 1
    all_goals try rfl
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt step hint]
  ring

theorem recover_metric (B d F : ℝ → ℝ) (r R : ℝ)
    (hr : 0 < r) (hbr : 0 < B r)
    (pos : ∀ x ∈ Set.uIcc r R, 0 < x ∧ 0 < B x)
    (speed : ∀ x ∈ Set.uIcc r R, HasDerivAt B (d x) x)
    (closure : ∀ x ∈ Set.uIcc r R,
      HasDerivAt F ((F x - 1)/x + 2*F x*d x / B x) x)
    (hint : IntervalIntegrable (fun x => 1/(x*B x)^2) MeasureTheory.volume r R) :
    F r = r * (B r)^2 * (F R / (R * (B R)^2) + ∫ x in r..R, 1/(x*B x)^2) := by
  have step : ∀ x ∈ Set.uIcc r R, HasDerivAt (fun t => -F t / (t * (B t)^2))
      (1/(x*B x)^2) x := by
    intro x hx
    obtain ⟨hp,hb⟩ := pos x hx
    have den := mul_pos hp (pow_pos hb 2)
    have ht := (closure x hx).neg.div
      ((hasDerivAt_id' x).mul ((speed x hx).pow 2)) den.ne'
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply] at ht
    convert ht using 1
    all_goals try rfl
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt step hint]
  simp only [neg_div]
  have hc : F R / (R * (B R)^2) + (-(F R / (R * (B R)^2)) - -(F r / (r * (B r)^2))) =
      F r / (r * (B r)^2) := by ring
  rw [hc]
  field_simp

theorem shared_speed (a f c : ℝ) (hc : 0 < c) : (a/c)*(f*c)=a*f := by
  field_simp

end PhysicsLab.NestedHorizons
