import ParityStrips.Propagation
import ParityStrips.Order

/-! Maximal eventual scalar recurrence order for open rectangular strips. -/
open Finset Module
open scoped Classical
noncomputable section
namespace ParityStrips
variable {w : ℕ}

def weights (b : Fin w → Bit) (i : Fin w) : ℤ := if b i = 0 then 2 else 1

theorem weights_spec (b : Fin w → Bit) :
    (∀ i, weights b i = 1 ∨ weights b i = 2) ∧ (Int.castRingHom Bit) ∘ weights b = b := by
  constructor
  · intro i; unfold weights; split <;> simp
  funext i
  rcases bits (b i) with h|h <;> simp [weights,h,CharTwo.two_eq_zero]

theorem universal_upper (T : Op (Fin w) ℝ) :
    ∃ r ≤ 2^w, ∃ c, Recurs (fun n => (T^n) empty ∅) r 0 c := by
  have h := recurrence T empty (LinearMap.proj ∅)
  simpa only [State, finrank_pi, Fintype.card_finset, Fintype.card_fin, LinearMap.proj_apply] using h

theorem exact_of_pattern {z : ℕ → ℤ} (h : Pattern z (2^w))
    (T : Op (Fin w) ℝ) (ht : ∀ n, (z n : ℝ) = (T^n) empty ∅) :
    ExactOrder (fun n => (z n : ℝ)) (2^w) := by
  have lb := fun r N c (hr : Recurs (fun n => (z n : ℝ)) r N c) =>
    obstruction (by positivity) h hr
  refine ⟨?_,lb⟩
  obtain ⟨r,hr,c,hc⟩ := universal_upper T
  have eq : (fun n => (z n : ℝ)) = fun n => (T^n) empty ∅ := funext ht
  rw [← eq] at hc
  exact ⟨c, le_antisymm hr (lb _ _ _ hc) ▸ hc⟩

theorem row_pattern (hw : 0 < w) :
    ∃ b : Fin w → Bit, ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1 := by
  obtain ⟨y,hy⟩ := primitive hw
  obtain ⟨L,h1,h2⟩ := form_exists hw hy
  exact ⟨label L (freq y), parity hw hy (L:=L) ⟨h1,h2⟩⟩

theorem integer_lifts {b : Fin w → Bit}
    (hb : ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1)
    (a : Fin w → ℤ) (ha : (Int.castRingHom Bit) ∘ a = b) :
    Pattern (partition a) (2^w) ∧ ExactOrder (fun n => ((partition a n : ℤ) : ℝ)) (2^w) := by
  have h : Pattern (partition a) (2^w) := by
    intro n
    rw [← hb n, ← ha, ← map_partition]
    rfl
  exact ⟨h, exact_of_pattern h (column ((Int.castRingHom ℝ) ∘ a))
    (map_partition (Int.castRingHom ℝ) a)⟩

/-- All widths, two positive weights, a single row design for every length.
The upper recurrence starts at zero. The lower bound permits arbitrary delay. -/
theorem maximal_order (w : ℕ) (hw : 0 < w) :
    ∃ a : Fin w → ℤ, (∀ i, a i = 1 ∨ a i = 2) ∧
      (∀ n, ((partition a n : ℤ) : ZMod 2) = 0 ↔ 2^w+1 ∣ n+1) ∧
      ExactOrder (fun n => ((partition a n : ℤ) : ℝ)) (2^w) := by
  obtain ⟨b,hb⟩ := row_pattern hw
  exact ⟨weights b,(weights_spec b).1,integer_lifts hb _ (weights_spec b).2⟩

end ParityStrips
