import Sharpness
import Transfer

/-! Necessary conditions with the original power series and shift.
The definition below follows statements/mo-151173.lean. -/
namespace OMA.S_mo_151173
noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

open PowerSeries

theorem sameFactor : signedFactor = Window.signedFactor := rfl

/-- Every possible solution of the infinite problem satisfies both finite tests. -/
theorem necessary (ε : ℕ → ℕ → ℤ) (ha : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (h0 : ∀ k, ε k 0 = 1)
    (hf : ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k)) ∈
        ({-1, 0, 1} : Set ℤ)) :
    (∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 52 ∧ ε k j ≠ ε k 1 ^ j) ∧
    (∃ k ∈ Finset.Icc 1 9, ∃ j, k*j ≤ 60 ∧ ε k j ≠ Window.seed k j) :=
  ⟨Window.deviation52 ε ha h0 (fun m _ => hf m), Window.mustChange ε ha (fun m _ => hf m)⟩

#print axioms necessary
end OMA.S_mo_151173
