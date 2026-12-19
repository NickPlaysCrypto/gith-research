import Coverage
import CoverSound
import Exclude
import CheckParity

/-! Forcing the first departure from geometric rows by exponent 52. -/
namespace Window
open PowerSeries

def parts : List ℕ := [1,2,3,4,5,6,7,8,9]

theorem correct84 {a : Stream} (ha : UnitSigns a) :
    Correct a 84 parts 9618207634146415600063739 := by
  have h9 := next ha (initial a 84) step84_9
  have h8 := next ha h9 step84_8
  have h7 := next ha h8 step84_7
  have h6 := next ha h7 step84_6
  have h5 := next ha h6 step84_5
  have h4 := next ha h5 step84_4
  have h3 := next ha h4 step84_3
  have h2 := next ha h3 step84_2
  have h1 := next ha h2 step84_1
  exact h1

theorem refutations (ps : Rows) (hp : ps ∈ known) :
    ∃ t, valid 53 31 (parity 9618207634146415600063739 53 31) ps t = true := by
  rw [odd53]
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨proof0,valid0⟩
  · exact ⟨proof1,valid1⟩
  · exact ⟨proof2,valid2⟩
  · exact ⟨proof3,valid3⟩
  · exact ⟨proof4,valid4⟩
  · exact ⟨proof5,valid5⟩
  · exact ⟨proof6,valid6⟩
  · exact ⟨proof7,valid7⟩
  · exact ⟨proof8,valid8⟩
  · exact ⟨proof9,valid9⟩
  · exact ⟨proof10,valid10⟩
  · exact ⟨proof11,valid11⟩

lemma restrict {g : PowerSeries ℤ} {n m : ℕ} (h : Flat g n) (le : m ≤ n) :
    Flat g m := fun i hi => h i (lt_of_lt_of_le hi le)

theorem firstChange {a : Stream} (ha : UnitSigns a) (h0 : a 1 0 = 1)
    (flat : Flat (series a parts) 84) :
    ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 52 ∧ a k j ≠ a k 1 ^ j := by
  let ks := [2,3,4,5,6,7,8,9]
  have hl : ∀ k ∈ ks, k ∈ Finset.Icc 2 9 := by decide
  by_contra no
  have geo : ∀ k ∈ ks, ∀ j, k*j < 52+1 → a k j = a k 1 ^ j := by
    intro k hk j hj
    by_contra hn
    exact no ⟨k,hl k hk,j,by omega,hn⟩
  have mem := included ha h0 ks known 52 (restrict flat (by decide)) geo covered
  obtain ⟨t,h⟩ := refutations _ mem
  exact exclude ha parts (lo:=53) (len:=31) (by decide) (by decide)
    (correct84 ha) t h flat

theorem deviation52 (a : ℕ → ℕ → ℤ)
    (ha : ∀ k j, a k j = 1 ∨ a k j = -1) (h0 : ∀ k, a k 0 = 1)
    (hf : ∀ m < 93, coeff m (X^9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
       ({-1,0,1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 52 ∧ a k j ≠ a k 1 ^ j := by
  apply firstChange ha (h0 1)
  intro i hi
  have h := hf (i+9) (by omega)
  rw [coeff_X_pow_mul, show Finset.Icc 1 9 = parts.toFinset by decide,
    List.prod_toFinset _ (by decide : parts.Nodup)] at h
  exact h

#print axioms deviation52
end Window
