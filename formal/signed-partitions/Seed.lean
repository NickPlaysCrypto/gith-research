import Mathlib.RingTheory.PowerSeries.Basic
/- Adapted from lefttosolve2/open-math-agents PR 112141 by masmt555 (Apache-2.0).
Statement definition from statements/mo-151173.lean. The signed rows, convolution
history, and cutoff here are new. This is a finite witness, not a solution. -/
namespace SignedPartition
noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

open PowerSeries
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first 113 unshifted coefficients have a simultaneous signed witness.
The masks record the negative signs in the nine rows starting at multiplicity one. -/
theorem seed112 : ∃ a : ℕ → ℕ → ℤ,
    (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    (∀ k ∈ Finset.Icc 2 9, ∀ j, k*j ≤ 51 → a k j = a k 1 ^ j) ∧
    a 2 26 ≠ a 2 1 ^ 26 ∧
    ∀ i < 113, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1 := by
  let masks : Array ℕ := #[1627835658599991196380392623214006, 22039740207333376, 130690012501, 56205312, 3205120, 113749, 896, 7573, 512]
  let a (k j : ℕ) : ℤ := if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1
  let base := Array.ofFn fun i : Fin 113 => if i.val = 0 then (1 : ℤ) else 0
  let step (k : ℕ) (prev : Array ℤ) : Array ℤ := Array.ofFn fun i : Fin 113 =>
    ∑ d ∈ Finset.range (i.val+1), if k ∣ d then a k (d/k) * (prev[i.val-d]?).getD 0 else 0
  have hcorrect (ks : List ℕ) (i : ℕ) (hi : i < 113) :
      ((ks.foldr step base)[i]?).getD 0 =
        coeff i ((ks.map fun k => signedFactor k (a k)).prod) := by
    induction ks generalizing i with
    | nil => simp [base,hi,coeff_one]
    | cons k ks ih =>
      simp only [List.foldr_cons, step,Array.getElem?_ofFn,hi,dif_pos,Option.getD_some,
        List.map_cons,List.prod_cons,coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [signedFactor,coeff_mk]
      rw [ih (i-d) (by omega)]
      split <;> simp [signedFactor]
  let parts : List ℕ := [1,2,3,4,5,6,7,8,9]
  let history : Array (Array ℤ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, -1, 1, -1, 1, -1, 1, 0, 0, 1, -1, 1, -1, 1, -1, 1, 0, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 1, -1, 1, -1, 1, 0, 0, -1, 1, 1, -1, 1, -1, 0, 0, -2, -1, 1, 1, -1, 1, -2, 0, 2, 0, -1, 1, 1, -1, 0, -2, -2, 0, 0, -1, 1, 1, 0],
    #[1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1, -1, 2, -1, 1, 0, 0, 1, -1, 2, -2, 2, -1, 1, 1, -1, 2, -2, 3, -2, 2, 0, 0, 2, -2, 3, -3, 3, -1, 1, 1, -1, 3, -3, 4, -2, 2, 0, 0, 2, -2, 4, -3, 3, -1, 1, 1, -1, 3, -2, 4, -2, 2, 0, 0, 2, -1, 3, -4, 3, -1, 1, 1, 2, 2, -3, 5, -3, 2, 0, 3, -1, 0, 4, -5, 4, -4, 4, -2, 3, 1, -2, 4, -6, 8, -4, 4, -2, 1, 1, -6, 8, -8, 6, -4, 4, -2, -3, 4],
    #[1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 2, -2, 2, -1, 0, 1, -2, 3, -3, 3, -2, 1, 1, -2, 4, -4, 4, -3, 2, 0, -2, 4, -4, 5, -4, 3, -1, -1, 3, -4, 5, -4, 4, -2, 1, 2, -3, 4, -4, 4, -1, 2, 0, -1, 3, -3, 4, -1, 1, 1, 1, 1, -2, 3, -1, 1, 2, 0, -2, 0, 2, 0, 1, 4, 0, -1, 3, -1, 1, -2, 1, -2, 1, 3, -4, 6, -3, 4, -1, 0, 1, -4, 7, -8, 7, -2, -1, 2, -4, 7, -11, 8, -5, 0, 4, -5, 9, -11, 7],
    #[1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 1, -1, 2, -2, 3, -1, 1, 1, -2, 4, -3, 4, -2, 1, 2, -2, 5, -4, 5, -2, 2, 2, -2, 5, -4, 6, -2, 3, 1, -1, 5, -3, 6, -3, 4, 1, 1, 4, -2, 6, -2, 5, 0, 2, 5, 0, 5, -1, 5, 2, 2, 4, 0, 6, 3, 5, 4, 1, 7, 2, 5, 2, -1, 7, 2, 9, 1, 5, 7, 1, 12, -2, 8, 1, 4, 10, -1, 11, -5, 12, 5, 3, 10, -5, 15, -1, 10, 2, 0, 15, -4, 16, -4, 7, 6, -4, 15, -10, 15, -3, 7, 10, -11],
    #[1, 0, 0, 0, 1, 1, -1, 1, 0, 2, 0, 0, 2, 0, 3, -1, 3, 1, 1, 3, 0, 5, -1, 4, 2, 3, 4, 0, 7, 1, 6, 2, 5, 6, 2, 8, 3, 9, 3, 7, 8, 6, 9, 4, 12, 7, 10, 8, 10, 13, 8, 13, 10, 15, 13, 13, 13, 14, 18, 15, 17, 16, 20, 19, 20, 21, 20, 24, 21, 27, 23, 24, 26, 26, 33, 25, 31, 31, 32, 36, 27, 41, 32, 37, 35, 37, 49, 30, 46, 39, 50, 43, 34, 56, 39, 58, 36, 54, 55, 45, 58, 40, 69, 44, 54, 52, 54, 64, 43, 65, 47, 64, 48],
    #[1, 0, 0, -1, 1, 1, 0, 0, -1, 2, 0, 1, 0, 0, 2, -1, 3, -1, 2, 0, 1, 3, -1, 3, -1, 4, 1, 1, 3, 0, 5, -1, 5, 1, 3, 3, 2, 6, 0, 5, 2, 6, 4, 2, 6, 3, 8, 2, 7, 5, 6, 6, 5, 9, 5, 8, 4, 9, 8, 9, 10, 6, 11, 3, 14, 10, 11, 8, 3, 20, 5, 17, 2, 13, 16, 3, 20, 1, 23, 2, 8, 20, 2, 25, -15, 27, 6, 15, 9, -7, 29, -12, 23, -7, 11, 11, -13, 27, -22, 28, -25, 14, -5, -9, 6, -31, 19, -32, 4, -26, -15, -6, -50],
    #[1, 0, 1, -1, 2, 0, 2, 0, 1, 2, 1, 3, 1, 3, 3, 2, 6, 1, 8, 1, 9, 4, 8, 7, 7, 11, 8, 12, 11, 12, 16, 11, 21, 12, 24, 15, 26, 21, 26, 26, 28, 32, 32, 34, 38, 37, 46, 39, 53, 44, 59, 50, 62, 59, 67, 69, 71, 76, 79, 83, 91, 87, 102, 90, 112, 102, 121, 114, 118, 130, 125, 147, 131, 150, 147, 151, 169, 152, 184, 156, 184, 180, 180, 205, 163, 226, 169, 231, 182, 216, 213, 198, 230, 189, 231, 204, 206, 233, 172, 257, 141, 263, 138, 240, 142, 193, 163, 153, 163, 117, 132, 109, 64],
    #[1, 1, 0, -1, 1, 1, 1, -1, 0, 0, 1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, -1, 0, 0, -1, 0, 1, 1, -1, -1, 1, -1, -1, 0, -1, -1, 0, 1, 1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, 0]]
  let row (i : ℕ) := (history[i]?).getD (#[] : Array ℤ)
  have hbase : base = row 0 := by decide +kernel
  have e1 : step 9 (row 0) = row 1 := by decide +kernel
  have e2 : step 8 (row 1) = row 2 := by decide +kernel
  have e3 : step 7 (row 2) = row 3 := by decide +kernel
  have e4 : step 6 (row 3) = row 4 := by decide +kernel
  have e5 : step 5 (row 4) = row 5 := by decide +kernel
  have e6 : step 4 (row 5) = row 6 := by decide +kernel
  have e7 : step 3 (row 6) = row 7 := by decide +kernel
  have e8 : step 2 (row 7) = row 8 := by decide +kernel
  have e9 : step 1 (row 8) = row 9 := by decide +kernel
  have result : parts.foldr step base = row 9 := by
    change step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 base)))))))) = _
    rw [hbase,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  have ok : ∀ i : Fin 113, |((row 9)[i.val]?).getD 0| ≤ 1 := by decide +kernel
  have hgeo : ∀ k : Fin 10, ∀ j : Fin 26, 2 ≤ k.val → k.val*j.val ≤ 51 →
      a k.val j.val = a k.val 1 ^ j.val := by decide +kernel
  have hbreak : a 2 26 ≠ a 2 1 ^ 26 := by decide +kernel
  refine ⟨a, fun k j => ?_, fun k => by simp [a], ?_, hbreak, fun i hi => ?_⟩
  · unfold a
    split <;> simp
  · intro k hk j hj
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have h2 := Nat.mul_le_mul_right j hk1
    exact hgeo ⟨k,by omega⟩ ⟨j,by omega⟩ hk1 hj
  · have h := ok ⟨i,hi⟩
    change |((row 9)[i]?).getD 0| ≤ 1 at h
    rw [← result, hcorrect _ _ hi] at h
    rwa [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]

end SignedPartition
#print axioms SignedPartition.seed112
