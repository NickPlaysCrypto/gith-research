module
public import Init

@[expose] public section
namespace Sun
def step (e m x : Nat) : Nat :=
  let y := Nat.mul x x
  let z := Nat.add (Nat.land y m) (Nat.mul 5 (Nat.shiftRight y e))
  Nat.add (Nat.land z m) (Nat.mul 5 (Nat.shiftRight z e))

def loop (e m : Nat) : Nat → Nat → Nat
  | 0 => step e m
  | i+1 => fun x => loop e m i (loop e m i x)

def rep (e m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => rep e m i (step e m x)

def test (e m : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => test e m i (loop e m 7 x)

def advance (e t x : Nat) : Nat :=
  let m := 2^e-1
  test e m (t/128) (rep e m (t%128) x)

inductive Run (e : Nat) : Nat → Nat → Prop where
  | start : Run e 0 2
  | more {n x y : Nat} (t : Nat) (p : Run e n x)
      (h : advance e t x = y) : Run e (n+t) y

def Witness (e : Nat) : Prop :=
  ∃ x, Run e e x ∧ x % (2^e - 5) % (2^64) ≠ 64

theorem close {e x : Nat} (h : Run e e x)
    (h1 : x % (2^e - 5) % (2^64) ≠ 64) : Witness e :=
  ⟨x, h, h1⟩
end Sun
