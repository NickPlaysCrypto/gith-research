import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Two parallel branches, each containing two series resistors.
   G groups equal resistances in each branch. S splits the pairs. -/
theorem series_pair_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let G := 1 / (a + a) + 1 / (b + b)
    let S := 1 / (a + b) + 1 / (a + b)
    G / S = 1 + (a - b)^2 / (4 * a * b) := by
  dsimp
  have hab : 0 < a + b := add_pos ha hb
  have haa : 0 < a + a := add_pos ha ha
  have hbb : 0 < b + b := add_pos hb hb
  rw [← two_mul (1 / (a + b))]
  field_simp
  ring
