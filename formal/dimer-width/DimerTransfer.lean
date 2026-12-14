import DimerTransfer.Rank
import DimerTransfer.Positive
import DimerTransfer.Surface
import DimerTransfer.Cover
import DimerTransfer.Errors

/-! Strip and cubic applications of the same finite transfer theorem.
The cubic application isolates the missing geometry and numerical evidence.
The hypotheses below are propositions, with no postulated instances. -/
noncomputable section
open Real Filter
open scoped Topology
namespace DimerTransfer

/-- The combinatorial reindexings still needed at a finite size.
Open sums with parameter n have n+1 slices. -/
def Geometry (m : ℕ) : Prop :=
  let L := side m
  firstSum L 3 = periodic (rightK (slabD (L := L)) slabM) L ∧
  openSum (slabD (L := L)) slabM faceGroups 5 =
    periodic (slice (sectionD ({0,5} : Finset (Fin 6))) (sectionM {0,5})) L ∧
  openSum (slabD (L := L)) slabM faceGroups 7 = periodic eight L ∧
  Tower (m+5) (periodic helix L) (firstSum L 1)

/-- The weaker analytic version only requires a common trial at both lengths. -/
def CutIdentities (m : ℕ) : Prop :=
  let L := side m
  Z L 4 = periodic (slabK L) L ∧
  (∃ v, moment (slabK L) v 6 = periodic six L ∧
        moment (slabK L) v 8 = periodic eight L) ∧
  Tower (m+5) (periodic helix L) (Z L 2)

theorem assemble_cuts {m : ℕ} (h : Geometry m) : CutIdentities m := by
  obtain ⟨h₄,h₆,h₈,ht⟩ := h
  refine ⟨(first_identity _ 3).trans (h₄.trans (slab_trace _ _).symm),
    ⟨secondVec (side m), (second_identity _ 5).trans (h₆.trans (six_symmetric_trace _)),
      (second_identity _ 7).trans h₈⟩, ?_⟩
  rwa [show Z (side m) 2 = firstSum (side m) 1 from first_identity _ 1]

/-- Finite witness comparisons for the precise transfers and constants. -/
def Checks : Prop := LowerCheck ∧ UpperCheck six 146 q6 ∧ UpperCheck helix 10 c13

theorem helical_bound {m : ℕ}
    (ht : Tower (m+5) (periodic helix (side m)) (Z (side m) 2))
    (hc : UpperCheck helix 10 c13) :
    Z (side m) 2 ≤ (4^13 * c13^(side m))^(side m) := by
  have hn := periodic_nonneg helix_nonneg (side m)
  have h := tower_bound hn ht
  rw [← side_power m] at h
  have h' := upper_checked helix_nonneg c_pos.le hc (side m)
  rw [ring_card] at h'
  exact h.trans (pow_le_pow_left₀ hn h' _)

theorem cubic_finite {m : ℕ} (hg : Geometry m) (hc : Checks) :
    endpoint - loss / (side m : ℝ) ≤ log (torus (side m)) / (side m : ℝ)^3 := by
  obtain ⟨hz,⟨v,h₆,h₈⟩,ht⟩ := assemble_cuts hg
  obtain ⟨hp,hq,hr⟩ := hc
  have lo : p8^(side m) ≤ periodic eight (side m) := lower_checked hp (halfSide m)
  have hi := upper_checked six_nonneg q_pos.le hq (side m)
  rw [six_card] at hi
  have p₆ : 0 < periodic six (side m) := six_pos (halfSide m)
  have p₈ := (pow_pos p_pos _).trans_le lo
  have p₂ := first_pos (side m)
  have h₂ := second_cut (side m) (halfSide m) rfl v hz h₆ h₈ p₆ p₈
  have p₄ := (pow_pos (div_pos p₈ p₆) _).trans_le h₂
  have h₁ := first_cut (side m) (halfSide m) rfl p₂ p₄
  exact finite_bound (by unfold halfSide; positivity) p₂ p₆ h₁ h₂ lo hi
    (helical_bound ht hr)

/-- Conditional lower bound on the limiting natural log per vertex. -/
theorem cubic_limit {ell : ℝ} (hg : ∀ m, Geometry m) (hc : Checks)
    (hlim : Tendsto (fun m => log (torus (side m)) / (side m : ℝ)^3) atTop (𝓝 ell)) :
    (4497599113198 : ℝ) / 10000000000000 ≤ ell :=
  pass_limit (M := fun m => torus (side m)) hlim (fun m => cubic_finite (hg m) hc)

theorem cubic_claim {ell : ℝ} (hg : ∀ m, Geometry m) (hc : Checks)
    (hlim : Tendsto (fun m => log (torus (side m)) / (side m : ℝ)^3) atTop (𝓝 ell)) :
    (4497599113 : ℝ) / 10000000000 ≤ ell :=
  round_down.trans (cubic_limit hg hc hlim)

end DimerTransfer
