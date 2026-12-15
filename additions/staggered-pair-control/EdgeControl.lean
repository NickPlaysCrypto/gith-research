import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/- One off-diagonal entry for a real symmetric hopping matrix.
   w is an edge weight. The two local diagonal signs are s and t. -/
theorem staggered_edge (w s t : ℝ) :
    (w * t + s * w = 0 ↔ w = 0 ∨ t = -s) ∧
    (t = s → w * t + s * w = 2 * s * w) := by
  constructor
  · rw [show w * t + s * w = w * (t + s) by ring, mul_eq_zero, add_eq_zero_iff_eq_neg]
  · intro h
    rw [h]
    ring
