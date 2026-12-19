import Series
import Parity
namespace Window
open PowerSeries

def Correct (a : Stream) (n : ℕ) (ks : List ℕ) (z : ℕ) :=
  ∀ i < n, coeff i (series a ks) % 2 = digit z i

theorem initial (a : Stream) (n : ℕ) : Correct a n [] 1 := by
  intro i _
  simp only [series, List.map_nil, List.prod_nil,coeff_one,digit,Nat.shiftRight_eq_div_pow]
  split
  · next h => subst i; decide
  · next h =>
    have ht : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) h
    rw [Nat.div_eq_of_lt ht]
    decide

theorem next {a : Stream} (ha : UnitSigns a) {n z k v : ℕ} {ks : List ℕ}
    (old : Correct a n ks z) (st : step n z k v = true) : Correct a n (k::ks) v := by
  intro i hi
  have ho := List.all_eq_true.mp st i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at ho
  rw [← ho]
  change coeff i (factors a k * series a ks) ≡ _ [ZMOD 2]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Nat.succ_eq_add_one]
  generalize i+1 = j
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    rw [Finset.sum_range_succ,accum]
    apply ih.add
    simp only [factors,signedFactor,coeff_mk]
    split
    · have hu : a k (j/k) ≡ 1 [ZMOD 2] := by
        rcases ha k (j/k) with h|h <;> rw [h]
        decide
      have hh : coeff (i-j) (series a ks) ≡ digit z (i-j) [ZMOD 2] :=
        (Int.mod_modEq _ _).symm.trans (by rw [old _ (by omega)])
      simpa only [one_mul] using hu.mul hh
    · simp

end Window
