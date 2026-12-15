import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem gap_readout (G M B s r w : ℝ) (g : 0 < G) (b : 0 < B) (p : 0 < r)
    (circular : r * w^2 = (M + B*s)*(G/r^2)) :
    (r^3*w^2/G - M)/B = s := by
  apply (div_eq_iff (ne_of_gt b)).2
  rw [sub_eq_iff_eq_add]
  apply (div_eq_iff (ne_of_gt g)).2
  rw [show r^3*w^2 = r*w^2*r^2 by ring, circular, mul_assoc,
      div_mul_cancel₀ G (ne_of_gt (pow_pos p 2))]
  ring

theorem depth_from_gaps (a b c d e u v w x y : ℝ) (total : a+b+c+d+e = 1) :
    a*u + b*v + c*w + d*x + e*y =
    y + a*(u-v) + (a+b)*(v-w) + (a+b+c)*(w-x) + (a+b+c+d)*(x-y) := by
  linear_combination y*total

theorem adjacent_signal (a b r s z : ℝ) (hr : 0 < r) (h : r < s) (hz : z ≠ 0) :
    (a+z)/r + (b-z)/s ≠ a/r + b/s := by
  have hinv := one_div_lt_one_div_of_lt hr h
  have hn : 1/r - 1/s ≠ 0 := ne_of_gt (sub_pos.mpr hinv)
  intro bad
  apply (mul_ne_zero hz hn)
  simp only [div_eq_mul_inv] at bad ⊢
  linear_combination bad

theorem noise_margin (p q y u v : ℝ) (hp : |y-p| ≤ u) (hq : |y-q| ≤ v) :
    |p-q| ≤ u+v := by
  rcases abs_le.mp hp with ⟨ha,hb⟩
  rcases abs_le.mp hq with ⟨hc,hd⟩
  apply abs_le.mpr
  constructor <;> linarith

end PhysicsLab.NestedHorizons
