import Window
namespace Window

def digit (z i : ℕ) : ℤ := Int.ofNat ((z >>> i) % 2)

def accum (z k i : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => accum z k i j + if k ∣ j then digit z (i-j) else 0

def step (n z k out : ℕ) : Bool :=
  (List.range n).all fun i => decide (accum z k i (i+1) % 2 = digit out i)

def parity (z lo len : ℕ) : List ℕ :=
  (List.range' lo len).filter fun i => decide (digit z i ≠ 0)

end Window
