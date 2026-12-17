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

/- The fermionic Cayley witness. y is twice a cross-block singular value. -/
def rad (y : ℝ) := Real.sqrt ((1-y)^2 + y^2)
def payoff (y k : ℝ) := ((1+y*k)^2-k^2*(1-y)^2)/(1+k^2)

theorem rad_sq (y : ℝ) : (rad y)^2 = (1-y)^2 + y^2 :=
  Real.sq_sqrt (by positivity)

theorem cayley_slack (y k : ℝ) :
    (1-y+rad y) * ((1+k^2)*(y+rad y) - ((1+y*k)^2-k^2*(1-y)^2)) =
    ((1-y+rad y)*k-y)^2 := by
  linear_combination rad_sq y

theorem den_pos (y : ℝ) (hy : y ≤ 1) : 0 < 1-y+rad y := by
  have pos : 0 < rad y := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (y - 1/2)])
  linarith

theorem best_witness (y : ℝ) (hy : y ≤ 1) :
    (∀ k : ℝ, payoff y k ≤ y+rad y) ∧
    payoff y (y/(1-y+rad y)) = y+rad y := by
  have hp := den_pos y hy
  constructor
  · intro k
    rw [payoff, div_le_iff₀ (by positivity)]
    have h := cayley_slack y k
    have h' := nonneg_of_mul_nonneg_right (h.symm ▸ sq_nonneg ((1-y+rad y)*k-y) :
        0 ≤ (1-y+rad y) * ((1+k^2)*(y+rad y) - ((1+y*k)^2-k^2*(1-y)^2))) hp
    nlinarith
  · set d := 1-y+rad y
    have h := cayley_slack y (y/d)
    have hy' : d*(y/d)-y = 0 := by field_simp; ring
    rw [show 1-y+rad y = d from rfl, hy', zero_pow (by decide : 2 ≠ 0)] at h
    have h' := (mul_eq_zero.mp h).resolve_left (ne_of_gt hp)
    rw [payoff, div_eq_iff (by positivity)]
    nlinarith

theorem pair_bounds (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    1+y^2/2 ≤ y+rad y ∧ y+rad y ≤ 1+y := by
  have hr : 0 ≤ rad y := Real.sqrt_nonneg _
  have lo : 0 ≤ 1-y+y^2/2 := by nlinarith
  have id : (rad y)^2 - (1-y+y^2/2)^2 = y^3*(1-y/4) := by
    linear_combination rad_sq y
  have aux : 0 ≤ y^3*(1-y/4) := mul_nonneg (by positivity) (by linarith)
  constructor
  · nlinarith [sq_nonneg (rad y - (1-y+y^2/2))]
  · nlinarith [rad_sq y]


end
end ChannelAudit
