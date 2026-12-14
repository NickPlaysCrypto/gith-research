import DimerBounds.Families
import DimerBounds.W2
import DimerBounds.W3
import DimerBounds.W4
import DimerBounds.W5
import DimerBounds.W6

/-! The two generic lower bounds, with no external hypotheses at small widths. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

theorem generic_mono {w t s : ℕ} (h : GenericBound w t) (hs : s ≤ t) : GenericBound w s := by
  obtain ⟨E, fin, alg, bound⟩ := h
  exact ⟨E, fin, alg, fun a ha he r N c recu => hs.trans (bound a ha he r N c recu)⟩

theorem generic_linear (w : ℕ) : GenericBound w (w/2+1) :=
  ⟨∅, Set.finite_empty, fun _ he => he.elim, fun a ha _ => width_bound w a ha⟩

/-- All widths up to six. The proof uses only checked combinatorial data. -/
theorem small_quadratic (w : ℕ) (hw : w ≤ 6) :
    GenericBound w (w/2*(w/2+1)+1) := by
  have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact generic_linear 0
  · exact generic_linear 1
  · exact width2_generic
  · exact width3_generic
  · exact generic_mono width4_generic (by decide)
  · exact generic_mono width5_generic (by decide)
  · exact generic_mono width6_generic (by decide)

/-- This also covers the odd widths 3 and 5 without any prime hypothesis. -/
theorem small_exponential (w : ℕ) (hw : w ≤ 5) : GenericBound w (3^(w/2)) := by
  have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact generic_linear 0
  · exact generic_linear 1
  · exact width2_generic
  · exact width3_generic
  · exact width4_generic
  · exact width5_generic

end DimerStrip
