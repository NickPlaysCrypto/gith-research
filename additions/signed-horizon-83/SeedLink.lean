import Series

namespace Window
open PowerSeries

def masks : Array ℕ :=
  #[1627835658599991196380392623214006, 22039740207333376, 130690012501, 56205312, 3205120, 113749, 896, 7573, 512]

def seed (k j : ℕ) : ℤ :=
  if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1

def agrees (a : Stream) (d : ℕ) :=
  ∀ k ∈ Finset.Icc 1 9, ∀ j, k*j ≤ d → a k j = seed k j

def fromSeed (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | d+1 => fromSeed k d + if k ∣ d then base^d * seed k (d/k) else 0

def seedPack (lo : ℕ) := [1,2,3,4,5,6,7,8,9].map fun k => (k,fromSeed k lo)

theorem pack_eq {a : Stream} {d : ℕ} (h : agrees a d) :
    pack a (d+1) [1,2,3,4,5,6,7,8,9] = seedPack (d+1) := by
  unfold pack seedPack
  apply List.map_congr_left
  intro k hk
  have inK : k ∈ Finset.Icc 1 9 :=
    (by decide : ∀ r ∈ [1,2,3,4,5,6,7,8,9], r ∈ Finset.Icc 1 9) k hk
  suffices e : ∀ i ≤ d+1, val (factors a k) i = fromSeed k i by rw [e _ le_rfl]
  intro i hi
  induction i with
  | zero => simp [fromSeed]
  | succ i ih =>
    rw [factor_succ,fromSeed,ih (by omega)]
    split
    · next he => rw [h k inK (i/k) (by rw [Nat.mul_div_cancel' he]; omega)]
    · rfl
end Window
