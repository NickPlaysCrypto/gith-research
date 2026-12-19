import Sharp
import CheckWitness

namespace Window
open PowerSeries

/-- Check the original nine masks from the earlier seed and the exact degree
of their first deviation. The same signs are used in both transfer tests. -/
theorem seed112 : ∃ a : ℕ → ℕ → ℤ,
    (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    (∀ k ∈ Finset.Icc 2 9, ∀ j, k*j ≤ 51 → a k j = a k 1 ^ j) ∧
    a 2 26 ≠ a 2 1 ^ 26 ∧
    ∀ i < 113, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1 := by
  have hgeo : ∀ k : Fin 10, ∀ j : Fin 26, 2 ≤ k.val → k.val*j.val ≤ 51 →
      seed k.val j.val = seed k.val 1 ^ j.val := by decide +kernel
  have hbreak : seed 2 26 ≠ seed 2 1 ^ 26 := by decide +kernel
  refine ⟨seed, fun k j => ?_, fun k => by simp [seed], ?_, hbreak, fun i hi => ?_⟩
  · unfold seed
    split <;> simp
  · intro k hk j hj
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have h2 := Nat.mul_le_mul_right j hk1
    exact hgeo ⟨k,by omega⟩ ⟨j,by omega⟩ hk1 hj
  · rw [show Finset.Icc 1 9 = parts.toFinset by decide,
      List.prod_toFinset _ (by decide : parts.Nodup)]
    change |coeff i (series seed [1,2,3,4,5,6,7,8,9])| ≤ 1
    rw [checkedSeed i hi]
    exact boundedSeed ⟨i,hi⟩

/-- For every horizon from 83 to 112 inclusive, 52 is the least degree
by which some row other than row 1 must have ceased to be geometric.
Degrees in this statement are before the shift by nine. -/
theorem sharp_cutoff (h t : ℕ) (lo : 83 ≤ h) (hi : h ≤ 112) :
    (∀ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) → (∀ k, a k 0 = 1) →
      (∀ i ≤ h, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) →
      ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ t ∧ a k j ≠ a k 1 ^ j) ↔ 52 ≤ t := by
  constructor
  · intro necessary
    obtain ⟨a,ha,h0,hgeo,_,hf⟩ := seed112
    have hflat : ∀ i ≤ h, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1 :=
      fun i h' => hf i (by omega)
    obtain ⟨k,hk,j,hj,hn⟩ := necessary a ha h0 hflat
    by_contra bad
    exact hn (hgeo k hk j (by omega))
  · intro ht a ha h0 hf
    have hflat : Flat (series a parts) 84 := by
      intro i hh
      have he := hf i (by omega)
      rw [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)] at he
      change |coeff i (series a parts)| ≤ 1 at he
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      obtain ⟨h1,h2⟩ := abs_le.mp he
      omega
    obtain ⟨k,hk,j,hj,hn⟩ := firstChange ha (h0 1) hflat
    exact ⟨k,hk,j,hj.trans ht,hn⟩

#print axioms sharp_cutoff
end Window
