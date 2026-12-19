import SeedLink

/-! Check finite sign witnesses using ten bits per intermediate
coefficient. A field encodes its integer plus 512. No range assumption on
an intermediate convolution is needed since every equality is checked in ℤ. -/

namespace Window
open PowerSeries

def readCell (z i : ℕ) : ℤ := Int.ofNat ((z >>> (10*i)) % 1024) - 512

def conv (a : Stream) (z k i : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => conv a z k i j + if k ∣ j then a k (j/k) * readCell z (i-j) else 0

def transition (a : Stream) (n z k w : ℕ) :=
  (List.range n).all fun i => decide (conv a z k i (i+1) = readCell w i)

def Matches (a : Stream) (n : ℕ) (ks : List ℕ) (z : ℕ) :=
  ∀ i < n, coeff i (series a ks) = readCell z i

theorem seedStep {a : Stream} {n : ℕ} {ks : List ℕ} {k z w : ℕ}
    (old : Matches a n ks z) (ok : transition a n z k w = true) : Matches a n (k::ks) w := by
  intro i hi
  have he := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [← of_decide_eq_true he]
  change coeff i (factors a k * series a ks) = _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
  generalize i+1 = d
  induction d with
  | zero => simp [conv]
  | succ d ih =>
    rw [Finset.sum_range_succ,conv,ih,old _ (by omega)]
    simp only [factors,signedFactor,coeff_mk]
    split <;> simp

end Window
