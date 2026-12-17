import Mathlib.Tactic.NormNum

/-!
# Integer checks for routing a finite spectral band

These lemmas cover only the indexing, dimension inequalities and distinct
residues. The complex Vandermonde argument and the spectral model are
separate mathematical inputs.
-/

namespace BandRouting

theorem total : (3 + 11 + 15 + 19 + 23 : ℕ) = 71 := by decide

theorem snapshots (n : ℕ) : 71 ≤ 23 * n ↔ 4 ≤ n := by omega

theorem injective_block (start width m i j : ℕ) (hw : width ≤ m)
    (hi : i < width) (hj : j < width)
    (h : (start + i) % m = (start + j) % m) : i = j := by
  have h1 := Nat.mod_add_div (start + i) m
  have h2 := Nat.mod_add_div (start + j) m
  rcases lt_trichotomy ((start+i)/m) ((start+j)/m) with hlt | he | hgt
  · have hle := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hle
    omega
  · rw [he] at h1
    omega
  · have hle := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hle
    omega

theorem routing (N m n k : ℕ) (hk : k < N) (h : N ≤ m * n) :
    k % m < m ∧ k / m < n ∧ k % m + m * (k / m) = k := by
  have hm : 0 < m := by
    by_contra! hbad
    have hzero : m = 0 := by omega
    simp [hzero] at h
    omega
  exact ⟨Nat.mod_lt k hm, (Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [Nat.mul_comm n m]; exact lt_of_lt_of_le hk h), Nat.mod_add_div k m⟩

theorem distinct_phases :
    (([-1, 6, -7, 10, -11] : List ℤ).map (fun z => z % 23)).Nodup := by
  decide

end BandRouting
