import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- First coordinate in volts, second in tenths of a volt.
   The CSV labels are checked independently in Reproduce.md. -/
theorem gate_mask_obstruction (a b c : ℝ) :
    let p := a * (-16) + b * 20 + c
    let q := a * (-26) + b * 26 + c
    let m := a * (-21) + b * 23 + c
    (p ≤ 0 → q ≤ 0 → m ≤ 0) ∧ (p < 0 → q < 0 → m < 0) := by
  dsimp
  constructor <;> intro hp hq <;> linarith
