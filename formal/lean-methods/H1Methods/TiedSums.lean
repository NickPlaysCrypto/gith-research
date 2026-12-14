import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Protect all exponent collisions during simultaneous digit corrections (A345397). -/

namespace H1Methods.TiedSums

open Finset

variable {α ι : Type*} [Fintype ι]

/-- The signature records how often each adjustable position occurs in a term. -/
def moved (b : α → ℤ) (σ : α → ι → ℤ) (δ : ι → ℤ) (K : ℤ) (x : α) : ℤ :=
  K * b x + ∑ i, σ x i * δ i

/-- A lower bound on the new gap, even if both terms move toward one another. -/
theorem gap {b : α → ℤ} {σ : α → ι → ℤ} {δ : ι → ℤ} {K D : ℤ}
    (hk : 0 ≤ K) (hb : ∀ x, |∑ i, σ x i * δ i| ≤ D)
    {x y : α} (h : b x < b y) :
    moved b σ δ K x + (K - 2 * D) ≤ moved b σ δ K y := by
  have hm := mul_le_mul_of_nonneg_left (show b x + 1 ≤ b y by omega) hk
  unfold moved
  linarith [(abs_le.mp (hb x)).2, (abs_le.mp (hb y)).1]

/-- Simultaneously protects ties and prevents accidental new ones. -/
theorem same_fiber {b : α → ℤ} {σ : α → ι → ℤ} {δ : ι → ℤ} {K D : ℤ}
    (ht : ∀ x y, b x = b y → σ x = σ y)
    (hb : ∀ x, |∑ i, σ x i * δ i| ≤ D) (hk : 2 * D < K) (x y : α) :
    moved b σ δ K x = moved b σ δ K y ↔ b x = b y := by
  constructor
  · intro he
    have hD := (abs_le.mp (hb x))
    have hK : 0 ≤ K := by omega
    rcases lt_trichotomy (b x) (b y) with h|h|h
    · have := gap hK hb h
      omega
    · exact h
    · have := gap hK hb h
      omega
  · intro h
    simp only [moved, h, ht x y h]

/-- Hence even weighted coefficients, including cancellations, are unchanged. -/
theorem coefficient {b : α → ℤ} {σ : α → ι → ℤ} {δ : ι → ℤ} {K D : ℤ}
    (ht : ∀ x y, b x = b y → σ x = σ y)
    (hb : ∀ x, |∑ i, σ x i * δ i| ≤ D) (hk : 2 * D < K)
    (s : Finset α) (w : α → ℤ) (x : α) :
    ∑ y ∈ s with moved b σ δ K y = moved b σ δ K x, w y =
      ∑ y ∈ s with b y = b x, w y := by
  simp only [same_fiber ht hb hk]

/-- Conversely a broken tie is detectable by one unit adjustment. -/
theorem necessary [DecidableEq ι] {b : α → ℤ} {σ : α → ι → ℤ} (K : ℤ)
    {x y : α} (e : b x = b y)
    (hall : ∀ δ, moved b σ δ K x = moved b σ δ K y) : σ x = σ y := by
  funext j
  simpa [moved, e] using hall (fun i => if i = j then 1 else 0)

end H1Methods.TiedSums
