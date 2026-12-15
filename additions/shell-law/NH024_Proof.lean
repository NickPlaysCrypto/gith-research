import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

namespace PhysicsLab.NestedHorizons

theorem unique_projection {X : Type} {n q : ℕ} (read : X → Fin n → ℝ)
    (sep : ∀ a b : X, a ≠ b → ∀ s : Finset (Fin n), s.card ≤ 2*q →
      ∃ i, i ∉ s ∧ read a i ≠ read b i)
    (y : Fin n → ℝ) (a b : X) (u v : Finset (Fin n))
    (cu : u.card ≤ q) (cv : v.card ≤ q)
    (ha : ∀ i, i ∉ u → read a i = y i) (hb : ∀ i, i ∉ v → read b i = y i) :
    a = b := by
  by_contra h
  have hc : (u ∪ v).card ≤ 2*q := by
    have hle := Finset.card_union_le u v
    omega
  obtain ⟨i, hi, diff⟩ := sep a b h (u ∪ v) hc
  have hn : ¬ (i ∈ u ∨ i ∈ v) := fun h' => hi (Finset.mem_union.mpr h')
  exact diff ((ha i (fun e => hn (Or.inl e))).trans (hb i (fun e => hn (Or.inr e))).symm)

theorem shell_secants (F g : ℝ → ℝ)
    (mean : ∀ x y : ℝ, 0 < x → 0 < y →
      F x - F y = (x-y) * g ((x+y)/2))
    (t R d : ℝ) (hd : 0 < d) (hdt : d < t) (ht : t < 2*R+d) :
    d*g t = (R+d-t)*g R + (t-R)*g (R+d) := by
  have u := mean (t-d) (t+d) (by linarith) (by linarith)
  have v := mean (t+d) (2*R+d-t) (by linarith) (by linarith)
  have w := mean (2*R+d-t) (t-d) (by linarith) (by linarith)
  rw [show (t-d+(t+d))/2 = t by ring] at u
  rw [show (t+d+(2*R+d-t))/2 = R+d by ring] at v
  rw [show (2*R+d-t+(t-d))/2 = R by ring] at w
  linear_combination (1/2)*u + (1/2)*v + (1/2)*w

theorem shell_rigidity (F V : ℝ → ℝ)
    (mean : ∀ x y : ℝ, 0 < x → 0 < y →
      F x - F y = (x-y) * (((x+y)/2) * V ((x+y)/2)))
    (r : ℝ) (hr : 0 < r) :
    r * V r = (2-r)*V 1 + 2*(r-1)*V 2 := by
  let d := min r 1 / 2
  have hmin : 0 < min r 1 := lt_min hr one_pos
  have hd : 0 < d := half_pos hmin
  have h1 : d < 1 := lt_of_lt_of_le (half_lt_self hmin) (min_le_right r 1)
  have h2 : d < r := lt_of_lt_of_le (half_lt_self hmin) (min_le_left r 1)
  have h := shell_secants F (fun x => x * V x) mean
  have a := h r (r+2) d hd h2 (by linarith)
  have b := h 1 (r+2) d hd h1 (by linarith)
  have c := h 2 (r+2) d hd (by linarith) (by linarith)
  apply mul_left_cancel₀ (ne_of_gt hd)
  linear_combination a - (2-r)*b - (r-1)*c

theorem shell_force (F V : ℝ → ℝ)
    (mean : ∀ x y : ℝ, 0 < x → 0 < y →
      F x - F y = (x-y) * (((x+y)/2) * V ((x+y)/2)))
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt V ((2*V 2 - 2*V 1) / r^2) r := by
  have h := ((hasDerivAt_inv (ne_of_gt hr)).const_mul
    (2*V 1 - 2*V 2)).const_add (2*V 2 - V 1)
  rw [show (2*V 1 - 2*V 2) * (-(r^2)⁻¹) = (2*V 2 - 2*V 1) / r^2 by
    rw [div_eq_mul_inv]; ring] at h
  apply HasDerivAt.congr_of_eventuallyEq h
  filter_upwards [eventually_gt_nhds hr] with x hx
  change V x = (2*V 2 - V 1) + (2*V 1 - 2*V 2) * x⁻¹
  apply mul_left_cancel₀ (ne_of_gt hx)
  rw [mul_add, mul_left_comm x (2*V 1 - 2*V 2), mul_inv_cancel₀ (ne_of_gt hx)]
  linear_combination shell_rigidity F V mean x hx

theorem newton_kernel_admits_refinement (A B x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (A*x^2/2 + B*x) - (A*y^2/2 + B*y) =
    (x-y) * (((x+y)/2) * (A + B/((x+y)/2))) := by
  have hm : (x+y)/2 ≠ 0 := ne_of_gt (by linarith)
  rw [mul_add ((x+y)/2), mul_div_cancel₀ B hm]
  ring

theorem quadratic_shell_shift (r s : ℝ) :
    ((r+s)^4 - (r-s)^4)/4 = 2*s*r*(r^2+s^2) := by
  ring

end PhysicsLab.NestedHorizons
