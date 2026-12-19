import TwoRows69
import Witness68

/-! The exact threshold for two rows to deviate from geometric signs.
The original shift by X^9 is part of the hypothesis. The argument h
counts degrees of the unshifted product, including the coefficient at h. -/
namespace SignedCover
open PowerSeries

def ForcesTwo (h : ℕ) : Prop :=
  ∀ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) → (∀ k, a k 0 = 1) →
  (∀ m < h+10, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
    ({-1,0,1} : Set ℤ)) →
  ∃ k ∈ Finset.Icc 1 9, ∃ l ∈ Finset.Icc 1 9, k ≠ l ∧
    (∃ j, k*j ≤ h ∧ a k j ≠ a k 1 ^ j) ∧
    (∃ j, l*j ≤ h ∧ a l j ≠ a l 1 ^ j)

theorem sharp_iff (h : ℕ) : ForcesTwo h ↔ 69 ≤ h := by
  constructor
  · intro force
    by_contra hsmall
    obtain ⟨a,ha,h0,geo,_,flat⟩ := witness68
    have hf : ∀ m < h+10, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))
        ∈ ({-1,0,1} : Set ℤ) := by
      intro m hm
      rw [coeff_X_pow_mul']
      split
      · exact flat _ (by omega)
      · simp
    obtain ⟨k,hk,l,hl,ne,⟨j,_,hj⟩,⟨i,_,hi⟩⟩ := force a ha h0 hf
    rcases Finset.mem_Icc.mp hk with ⟨hk1,hk9⟩
    rcases Finset.mem_Icc.mp hl with ⟨hl1,hl9⟩
    by_cases h2 : 2 ≤ k
    · exact hj (geo k (Finset.mem_Icc.mpr ⟨h2,hk9⟩) j)
    · exact hi (geo l (Finset.mem_Icc.mpr ⟨by omega,hl9⟩) i)
  · intro hh a ha h0 flat
    obtain ⟨k,hk,l,hl,ne,⟨j,hj,cj⟩,⟨i,hi,ci⟩⟩ :=
      two_deviations a ha h0 (fun m hm => flat m (by omega))
    exact ⟨k,hk,l,hl,ne,⟨j,hj.trans hh,cj⟩,⟨i,hi.trans hh,ci⟩⟩

/-- A necessary condition for any solution of the infinite problem. -/
theorem necessary (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 1 9, ∃ l ∈ Finset.Icc 1 9, k ≠ l ∧
      (∃ j, k*j ≤ 69 ∧ a k j ≠ a k 1 ^ j) ∧
      (∃ j, l*j ≤ 69 ∧ a l j ≠ a l 1 ^ j) :=
  two_deviations a ha h0 (fun m _ => hflat m)

end SignedCover
