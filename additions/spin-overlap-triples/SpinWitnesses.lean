import Std

/-! Four labelled binary replicas per example. Distances and gaps are scaled by 15.
The first array has a triangle and an isolated vertex in its graph of short pairs. -/
namespace SpinWitnesses

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def hd (a b : List Nat) : Nat :=
  (List.zipWith (fun x y => if x = y then 0 else 1) a b).sum

def folded (x : Nat) := 15 - ((15 - 2*x) + (2*x - 15))

def gap3 (a b c : Nat) : Nat :=
  max a (max b c) - max (min a b) (max (min b c) (min a c))

def gapSpin (a b c : List Nat) :=
  gap3 (folded (hd a b)) (folded (hd a c)) (folded (hd b c))

def profile (a b c d : List Nat) : Bool :=
  let rows := [a,b,c,d]
  let cols := List.zipWith (· + ·) (List.zipWith (· + ·) a b) (List.zipWith (· + ·) c d)
  let h := [hd a b, hd a c, hd a d, hd b c, hd b d, hd c d]
  rows.all (fun r => r.length == 15 && r.sum == 8 && r.all (· ≤ 1)) &&
    cols == [1,1,2,2,2,2,2,2,2,2,2,3,3,3,3] &&
    h.count 8 == 3 && h.count 10 == 3

def sumGaps (a b c d : List Nat) :=
  gapSpin a b c + gapSpin a b d + gapSpin a c d + gapSpin b c d

def tree_a : List Nat := [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

def tree_b : List Nat := [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1]

def tree_c : List Nat := [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0]

def tree_d : List Nat := [0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1]

theorem tree_witness : profile tree_a tree_b tree_c tree_d = true ∧ sumGaps tree_a tree_b tree_c tree_d = 0 := by decide

def path_a : List Nat := [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

def path_b : List Nat := [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0]

def path_c : List Nat := [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1]

def path_d : List Nat := [0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1]

theorem path_witness : profile path_a path_b path_c path_d = true ∧ sumGaps path_a path_b path_c path_d = 8 := by decide

def star_a : List Nat := [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

def star_b : List Nat := [0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1]

def star_c : List Nat := [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1]

def star_d : List Nat := [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1]

theorem star_witness : profile star_a star_b star_c star_d = true ∧ sumGaps star_a star_b star_c star_d = 12 := by decide

end SpinWitnesses
