import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace PhysicsLab.NestedHorizons

theorem strip_defect (w v : ℝ → ℝ) (x a : ℝ) (hw : 0 < w x) (hv : v x < 0)
    (dw : HasDerivAt w (v x) x) (dv : HasDerivAt v a x) :
    HasDerivAt (fun t => -Real.log (-v t * (1+w t) / w t))
      (-a/v x - -v x/(w x * (1+w x))) x := by
  have ho := add_pos zero_lt_one hw
  have hn : -v x * (1+w x) / w x ≠ 0 :=
    (div_pos (mul_pos (neg_pos.mpr hv) ho) hw).ne'
  have ht := (((dv.neg.mul (dw.const_add 1)).div dw hw.ne').log hn).neg
  simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply] at ht
  convert ht using 1
  all_goals try rfl
  field_simp
  ring

theorem charged_defect (w q : ℝ) (hw : 0 < w) :
    ((1-q)+(1+q)*w)/(1+w)^3 - (w*(1+w-q)/(1+w)^2)/(w*(1+w)) =
      q*w/(1+w)^3 := by
  have h := add_pos zero_lt_one hw
  field_simp
  ring

theorem layer_defect (r m d z : ℝ) (hr : 2 < r) :
    2*z*(2*m/r^2-d/r) - z*(1-2*m/r)/((r/2-1)*(r/2)) =
    2*z*((2*m-2)/(r*(r-2))-d/r) := by
  have hp : 0 < r := by linarith
  have hq : 0 < r - 2 := by linarith
  have ht : 0 < r / 2 - 1 := by linarith
  field_simp
  ring

theorem clock_product (z b k : ℝ) (h : 0 < z) :
    (z*k)*(b/z) = k*b := by
  field_simp

theorem packet_budget {ι : Type*} [Fintype ι] (p n g : ι → ℝ) (N : ℝ)
    (hp : ∑ i, p i = 1) (hn : ∑ i, p i * (g i * n i) = N) :
    ∑ i, p i * (g i * n i * (1+n i)) =
      N*(1+N) + ∑ i, p i * (g i * n i - N)^2 +
        ∑ i, p i * (g i * (1-g i)*n i^2) := by
  calc
    _ = ∑ i, (p i * (g i*n i - N)^2 + p i * (g i*(1-g i)*n i^2)
        + (1+2*N) * (p i * (g i*n i)) - N^2 * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hn, hp]
      ring

theorem two_bin_visible (a b : ℝ) :
    ((a - (a+b)/2)^2 + (b-(a+b)/2)^2)/2 = ((a-b)/2)^2 := by
  ring

end PhysicsLab.NestedHorizons
