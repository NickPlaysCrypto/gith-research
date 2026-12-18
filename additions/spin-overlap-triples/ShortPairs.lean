import Std

/-! With two possible edge lengths, a triple has a unique longest edge
exactly when two of its pairs are short. For four labelled replicas the
edge order is AB, AC, AD, BC, BD, CD. One denotes a short pair. -/
namespace ShortPairs

def wedge (a b c : Nat) : Nat :=
  if a + b + c = 2 then 1 else 0

def score (a b c d e f : Nat) :=
  wedge a b d + wedge a c e + wedge b c f + wedge d e f

theorem three_short (a b c d e f : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (h : a + b + c + d + e + f = 3) :
    score a b c d e f = 0 ∨ score a b c d e f = 2 ∨ score a b c d e f = 3 := by
  unfold score wedge
  split <;> split <;> split <;> split <;> omega

end ShortPairs

