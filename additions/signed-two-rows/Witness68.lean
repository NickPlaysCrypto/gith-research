import Packing69

/-!
# A witness one degree below the obstruction

The first row is encoded by the bits of a natural number. Rows 4, 6 and 8
alternate. The other five constrained rows are constant. The convolution
check is adapted from ../Seed.lean and masmt555's reduction of mo-151173
in lefttosolve2/open-math-agents, PR 112141 (Apache-2.0).
-/
namespace SignedCover
open PowerSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness68 : ∃ a : ℕ → ℕ → ℤ,
    (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    (∀ k ∈ Finset.Icc 2 9, ∀ j, a k j = a k 1 ^ j) ∧
    (a 1 2 ≠ a 1 1 ^ 2) ∧
    ∀ i < 69, coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ) := by
  let s (k : ℕ) : ℤ := if k = 4 ∨ k = 6 ∨ k = 8 then -1 else 1
  let a (k j : ℕ) : ℤ :=
    if k = 1 then
      if 0 < j ∧ (196124337889887707710 : ℕ).testBit (j-1) then -1 else 1
    else s k ^ j
  let base := Array.ofFn fun i : Fin 69 => if i.val = 0 then (1 : ℤ) else 0
  let step (k : ℕ) (prev : Array ℤ) : Array ℤ := Array.ofFn fun i : Fin 69 =>
    ∑ d ∈ Finset.range (i.val+1), if k ∣ d then a k (d/k) * (prev[i.val-d]?).getD 0 else 0
  have hcorrect (ks : List ℕ) (i : ℕ) (hi : i < 69) :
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
  let history : Array (Array ℤ) := #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, -1, 1, -1, 1, -1, 1, 0, 0, 1, -1, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1],
    #[1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1, -1, 2, -1, 1, 0, 0, 1, -1, 2, -2, 2, -1, 1, 1, -1, 2, -2, 3, -2, 2, 0, 0, 2, -2, 3, -3, 3, -1, 1, 1, -1, 3, -3, 4, -2, 2, 0, 0, 2, -2, 4, -3, 3, -1, 1, 1, -1, 3, -2, 4, -2, 2, 0, 0],
    #[1, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 1, -1, 2, -2, 2, -1, 0, 1, -2, 3, -3, 3, -2, 1, 1, -2, 4, -4, 4, -3, 2, 0, -2, 4, -4, 5, -4, 3, -1, -1, 3, -4, 5, -4, 4, -2, 1, 2, -3, 4, -4, 4, -3, 2, 0, -1, 3, -3, 4, -3, 3, -1, 1, 1, -2, 3, -3],
    #[1, 0, 0, 0, 0, 1, -1, 1, -1, 1, 1, -1, 2, -2, 3, -1, 1, 1, -2, 4, -3, 4, -2, 1, 2, -2, 5, -4, 5, -2, 2, 2, -2, 5, -4, 6, -2, 3, 1, -1, 5, -3, 6, -3, 4, 1, 1, 4, -2, 6, -2, 5, 0, 2, 3, 0, 5, -1, 5, 0, 4, 2, 2, 4, 1, 5, 0, 5, 1],
    #[1, 0, 0, 0, -1, 1, -1, 1, 0, 0, 2, -2, 2, -2, 1, 1, -1, 3, -3, 3, -2, 1, 1, -2, 4, -3, 4, -2, 1, 1, -2, 4, -3, 4, -2, 2, 1, -1, 3, -3, 4, -2, 3, 0, 0, 3, -2, 4, -2, 3, 0, 1, 2, -1, 3, -1, 3, 0, 2, 1, 1, 2, 0, 3, 0, 3, 0, 2, 1],
    #[1, 0, 0, 1, -1, 1, 0, 0, 1, 0, 2, -1, 2, 0, 0, 3, -1, 3, 0, 2, 1, 1, 3, -1, 5, 0, 3, 3, 1, 4, 1, 5, 1, 5, 3, 3, 6, 2, 6, 3, 6, 4, 6, 6, 4, 9, 4, 8, 7, 7, 8, 8, 9, 7, 11, 8, 10, 11, 10, 11, 12, 12, 11, 15, 12, 14, 15, 14, 15],
    #[1, 0, 1, 1, 0, 2, 0, 2, 1, 2, 3, 1, 5, 1, 5, 4, 4, 7, 4, 9, 5, 10, 8, 9, 13, 9, 16, 12, 17, 16, 18, 21, 19, 26, 22, 29, 28, 31, 34, 34, 40, 38, 46, 44, 50, 53, 54, 61, 61, 68, 69, 76, 78, 83, 89, 91, 99, 102, 109, 113, 121, 125, 132, 140, 144, 154, 159, 168, 174],
    #[1, 1, 0, 1, -1, -1, -1, -1, 0, 0, 1, 0, 1, 0, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, -1, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, -1, 1]]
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

  have ok : ∀ i : Fin 69, let v := ((row 9)[i.val]?).getD 0
                         v = -1 ∨ v = 0 ∨ v = 1 := by decide +kernel
  refine ⟨a, ?_, ?_, ?_, by decide +kernel, ?_⟩
  · intro k j
    by_cases hk : k = 1
    · simp only [a,hk,if_true]
      split <;> simp
    · simp only [a,hk,if_false]
      induction j with
      | zero => simp
      | succ j ih =>
        have hs : s k = -1 ∨ s k = 1 := by unfold s; split <;> simp
        rw [pow_succ]
        rcases ih with h | h <;> rw [h] <;> rcases hs with h' | h' <;> rw [h'] <;> decide
  · intro k
    simp [a]
  · intro k hk j
    have hn : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [a,hn]
  · intro i hi
    have h := ok ⟨i,hi⟩
    change ((row 9)[i]?).getD 0 ∈ ({-1,0,1} : Set ℤ) at h
    rw [← result, hcorrect _ _ hi] at h
    rwa [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]

end SignedCover
