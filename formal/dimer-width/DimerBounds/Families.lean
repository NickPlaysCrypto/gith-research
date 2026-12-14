import DimerBounds.Radicals
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Countable

/-! Simultaneous bounds and an unbounded subsequence of admissible widths. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

def SelectedWidth (w : ℕ) := Nat.Prime (w+1) ∧ Odd (w+1) ∧ w+1 ≠ 7

def OrderAtLeast (w : ℕ) (a : ℝ) (s : ℕ) : Prop :=
  ∀ (r N : ℕ) (c : ℕ → ℝ), Recurs (partition w a) r N c → s ≤ r

theorem selected_unbounded (k : ℕ) : ∃ w ≥ k, SelectedWidth w := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (k+8)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
  exact ⟨w, by omega, prime, prime.odd_of_ne_two (by omega), by omega⟩

theorem one_exception_set
    (st : ∀ w, StanleyEven w)
    (sq : ∀ w, SelectedWidth w → IndependentSquares (cosineField w) (radical w)) :
    ∃ E : Set ℝ, E.Countable ∧ (∀ a ∈ E, IsAlgebraic ℤ a) ∧
      ∀ a : ℝ, 0 < a → a ∉ E →
        (∀ w : ℕ, OrderAtLeast w a (w/2*(w/2+1)+1)) ∧
        (∀ k : ℕ, ∃ w ≥ k, SelectedWidth w ∧ OrderAtLeast w a (3^(w/2))) := by
  have quad : ∀ w, GenericBound w (w/2*(w/2+1)+1) := fun w => generic_quadratic (st w)
  have exp : ∀ w : {w // SelectedWidth w}, GenericBound w.val (3^(w.val/2)) :=
    fun w => generic_of_square_classes (st w) (sq w w.property)
  unfold GenericBound at quad exp
  choose Q hQ qAlg qBound using quad
  choose B hB bAlg bBound using exp
  refine ⟨(⋃ w, Q w) ∪ (⋃ w, B w), (Set.countable_iUnion fun w => (hQ w).countable).union
    (Set.countable_iUnion fun w => (hB w).countable), ?_, ?_⟩
  · intro a ha
    rcases ha with h | h
    · obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
      exact qAlg w a hw
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    exact bAlg w a hw
  intro a ha h
  constructor
  · exact fun w => qBound w a ha (fun hw => h (Or.inl (Set.mem_iUnion.mpr ⟨w,hw⟩)))
  intro k
  obtain ⟨w,hw,sel⟩ := selected_unbounded k
  refine ⟨w,hw,sel,bBound ⟨w,sel⟩ a ha ?_⟩
  exact fun hmem => h (Or.inr (Set.mem_iUnion.mpr ⟨⟨w,sel⟩,hmem⟩))

end DimerStrip
