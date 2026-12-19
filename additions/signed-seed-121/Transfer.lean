import Fixed60
import FixedLink
namespace Window
open PowerSeries

theorem correct122 {a : Stream} (ha : UnitSigns a) :
    Correct a 122 [1,2,3,4,5,6,7,8,9] 3989835676846674505225185203159946491 := by
  have h9 := next ha (initial a 122) step122_9
  have h8 := next ha h9 step122_8
  have h7 := next ha h8 step122_7
  have h6 := next ha h7 step122_6
  have h5 := next ha h6 step122_5
  have h4 := next ha h5 step122_4
  have h3 := next ha h4 step122_3
  have h2 := next ha h3 step122_2
  exact next ha h2 step122_1

set_option maxHeartbeats 4000000 in
theorem seed60 : seedPack 61 = rootSeed60 := by decide +kernel

/-- No choice of signs extending the seed at exponents up to 60
can keep all coefficients in {-1,0,1} through exponent 121. -/
theorem fixed60 (a : Stream) (ha : UnitSigns a)
    (hf : ∀ i < 122, coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) : ¬ agrees a 60 :=
  fromSample ha (len:=61) (by decide) (correct122 ha) proofSeed60
    (by rw [odd61,seed60]; exact validSeed60) hf

/-- Every such flat signing must change the specified array of signs by 60. -/
theorem mustChange (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (hf : ∀ m < 131, coeff m (X^9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 1 9, ∃ j, k*j ≤ 60 ∧ a k j ≠ seed k j := by
  by_contra no
  have hf' : ∀ i < 122, coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ) := by
    intro i hi
    have v := hf (i+9) (by omega)
    rwa [coeff_X_pow_mul] at v
  apply fixed60 a ha hf'
  intro k hk j hj
  by_contra hn
  exact no ⟨k,hk,j,hj,hn⟩

#print axioms fixed60
#print axioms mustChange
end Window
