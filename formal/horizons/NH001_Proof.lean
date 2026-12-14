import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem dilation_area (s x y : ℝ → ℝ) (t u v w : ℝ)
    (hs : HasDerivAt s u t) (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) :
    (s t * x t) * deriv (fun z => s z * y z) t -
      (s t * y t) * deriv (fun z => s z * x z) t =
      (s t) ^ 2 * (x t * w - y t * v) := by
  change s t * x t * deriv (s * y) t - s t * y t * deriv (s * x) t = _
  rw [(hs.mul hy).deriv, (hs.mul hx).deriv]
  ring

theorem no_turn_from_dilation (s x y : ℝ → ℝ) (t u v w : ℝ)
    (hs : HasDerivAt s u t) (hx : HasDerivAt x v t) (hy : HasDerivAt y w t)
    (hzero : x t * w - y t * v = 0) :
    (s t * x t) * deriv (fun z => s z * y z) t -
      (s t * y t) * deriv (fun z => s z * x z) t = 0 := by
  rw [dilation_area s x y t u v w hs hx hy, hzero, mul_zero]

theorem period_ratio_drift (clock orbit : ℝ → ℝ) (t dc do' : ℝ)
    (hc : HasDerivAt clock dc t) (ho : HasDerivAt orbit do' t)
    (hc0 : clock t = 1) (ho0 : orbit t = 1) :
    HasDerivAt (fun z => clock z / orbit z) (dc - do') t := by
  have hn : orbit t ≠ 0 := by rw [ho0]; exact one_ne_zero
  have hd := hc.fun_div ho hn
  rw [hc0, ho0, mul_one, one_mul, one_pow, div_one] at hd
  exact hd

theorem equal_drift_invisible (clock orbit : ℝ → ℝ) (t d : ℝ)
    (hc : HasDerivAt clock d t) (ho : HasDerivAt orbit d t)
    (hc0 : clock t = 1) (ho0 : orbit t = 1) :
    deriv (fun z => clock z / orbit z) t = 0 := by
  rw [(period_ratio_drift clock orbit t d d hc ho hc0 ho0).deriv, sub_self]

end PhysicsLab.NestedHorizons
