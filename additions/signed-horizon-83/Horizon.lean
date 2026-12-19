import Sharp
import CheckEdge

namespace Window
open PowerSeries

/-- At degree 82 a flat product can still have all eight geometric rows
through degree 52. The degree-one sign of row 1 is unrestricted. -/
theorem survivor82 :
    (∀ k j, Edge.seed k j = 1 ∨ Edge.seed k j = -1) ∧ (∀ k, Edge.seed k 0 = 1) ∧
    (∀ k ∈ Finset.Icc 2 9, ∀ j, k*j ≤ 52 → Edge.seed k j = Edge.seed k 1 ^ j) ∧
    ∀ i ≤ 82, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (Edge.seed k))| ≤ 1 := by
  have hgeo : ∀ k : Fin 10, ∀ j : Fin 27, 2 ≤ k.val → k.val*j.val ≤ 52 →
      Edge.seed k.val j.val = Edge.seed k.val 1 ^ j.val := by decide +kernel
  refine ⟨fun k j => ?_, fun k => by simp [Edge.seed], ?_, fun i hi => ?_⟩
  · unfold Edge.seed
    split <;> simp
  · intro k hk j hj
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have h2 := Nat.mul_le_mul_right j hk1
    exact hgeo ⟨k,by omega⟩ ⟨j,by omega⟩ hk1 hj
  · rw [show Finset.Icc 1 9 = parts.toFinset by decide,
      List.prod_toFinset _ (by decide : parts.Nodup)]
    change |coeff i (series Edge.seed [1,2,3,4,5,6,7,8,9])| ≤ 1
    rw [Edge.checkedSeed i (by omega)]
    exact Edge.boundedSeed ⟨i,by omega⟩

/-- The first horizon that forces a change by exponent 52 is exactly 83.
This equivalence makes no existence assertion at horizons above 82. -/
theorem sharp_horizon (h : ℕ) :
    (∀ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) → (∀ k, a k 0 = 1) →
      (∀ i ≤ h, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) →
      ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 52 ∧ a k j ≠ a k 1 ^ j) ↔ 83 ≤ h := by
  constructor
  · intro necessary
    by_contra bad
    obtain ⟨ha,h0,hg,hf⟩ := survivor82
    obtain ⟨k,hk,j,hj,hn⟩ := necessary Edge.seed ha h0 (fun i hi => hf i (by omega))
    exact hn (hg k hk j hj)
  · intro ht a ha h0 hf
    apply firstChange ha (h0 1)
    intro i hi
    have he := hf i (by omega)
    rw [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)] at he
    change |coeff i (series a parts)| ≤ 1 at he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    obtain ⟨h1,h2⟩ := abs_le.mp he
    omega

#print axioms sharp_horizon
end Window
