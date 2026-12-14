import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Outward rounding of the cubic certificate. The three inputs are rational
targets. This file proves the log comparison independently of witness search. -/
noncomputable section
open Finset Real
namespace DimerTransfer

def p8 : ℝ := 164817525859 / 25000
def q6 : ℝ := 74345473750302653 / 500000000000
def c13 : ℝ := 2708525515063 / 1000000000000
def endpoint : ℝ := 4497599113198 / 10000000000000

lemma p_pos : 0 < p8 := by norm_num [p8]
lemma q_pos : 0 < q6 := by norm_num [q6]
lemma c_pos : 0 < c13 := by norm_num [c13]

/- A rational point just below tanh((log(p8/(q6*c13^2)))/16) for range reduction.
The eight odd terms underestimate half the logarithm. -/
set_option maxHeartbeats 800000 in
theorem exact_log : endpoint ≤ (log p8 - log q6 - 2 * log c13) / 4 := by
  let x : ℝ := 1119685118124048 / 10000000000000000
  have h := Real.sum_range_le_log_div (x := x) (by norm_num [x]) (by norm_num [x]) 8
  have h₁ : endpoint ≤ 4 * ∑ i ∈ range 8, x ^ (2*i+1) / (2*(i:ℝ)+1) := by
    norm_num [sum_range_succ, endpoint, x]
  have h₂ : ((1+x)/(1-x))^8 ≤ p8 / (q6*c13^2) := by
    norm_num [x, p8, q6, c13]
  have hl := Real.log_le_log (by norm_num [x]) h₂
  rw [Real.log_pow, Real.log_div p_pos.ne' (mul_pos q_pos (pow_pos c_pos 2)).ne',
      Real.log_mul q_pos.ne' (pow_pos c_pos 2).ne', Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl, h, h₁]

theorem round_down : (4497599113 : ℝ) / 10000000000 ≤ endpoint := by norm_num [endpoint]

end DimerTransfer
