import Invariant.Fiber

namespace Invariant
open Counts

def quarticWeights : Fin 3 → ℕ := ![16,81,256]
def start257 : Counts (Fin 3) := ⟨1, ![0,0,1]⟩
def alternate257 : Counts (Fin 3) := ⟨0, ![11,1,0]⟩
abbrev UnitMove (a b : Counts (Fin 3)) :=
  Expand quarticWeights a b ∨ Expand quarticWeights b a

private def potential (c : Counts (Fin 3)) : ℤ := c.other 0 + (c.other 1 : ℤ) - c.other 2

private theorem expansionBound {a b : Counts (Fin 3)} (e : Expand quarticWeights a b) :
    potential a ≤ potential b + 1 ∧ potential b ≤ potential a + 1 := by
  cases e with
  | one c i =>
    fin_cases i <;> simp [potential,addItem,addUnits] <;> omega

private theorem pathBound {a b n} (p : Steps UnitMove n a b) :
    potential b ≤ potential a + n := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    rcases e with f|f
    · have := (expansionBound f).2
      omega
    · have := (expansionBound f).1
      omega

theorem C3_exact_distance :
    Steps UnitMove 13 start257 alternate257 ∧
      ∀ n, Steps UnitMove n start257 alternate257 → 13 ≤ n := by
  constructor
  · have hm : mass quarticWeights start257 = mass quarticWeights alternate257 := by decide
    exact C3_connect quarticWeights start257 alternate257 hm
  · intro n p
    have h := pathBound p
    change (12 : ℤ) ≤ -1 + n at h
    omega

/-- Starting from the two-term representation, the first move must expand its four. -/
theorem C3_forced_expansion {b : Counts (Fin 3)} (e : UnitMove start257 b) :
    b = canonical 257 := by
  rcases e with expand | contract
  · generalize h : start257 = a at expand
    cases expand with
    | one c i =>
      have hu := congrArg Counts.units h
      have hv (j : Fin 3) := congrArg (fun a : Counts (Fin 3) => a.other j) h
      apply Counts.ext
      · have atIndex := hv i
        fin_cases i <;> simp [start257,addItem,addUnits,canonical,quarticWeights] at hu atIndex ⊢
        omega
      · funext j
        have atIndex := hv i
        have atJ := hv j
        fin_cases i <;> fin_cases j <;>
          simp [start257,addItem,addUnits,canonical] at atIndex atJ ⊢ <;> omega
  · generalize h : start257 = a at contract
    cases contract with
    | one c i =>
      have hu := congrArg Counts.units h
      fin_cases i <;> simp [start257,addUnits,quarticWeights] at hu

end Invariant
