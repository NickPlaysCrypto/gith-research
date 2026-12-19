import Sharp

/-! Deliberately broken certificates. Each result is checked in the kernel. -/
namespace Window.Controls

def check2 (t : ModCut.Tree) (rs : Rows := root2) :=
  quick 53 31 (parity 9618207634146415600063739 53 31) rs t

def zeroFirst : ModCut.Tree → ModCut.Tree
  | .leaf _ => .leaf 0
  | .split i l r => .split i (zeroFirst l) r

def justLeft : ModCut.Tree → ModCut.Tree
  | .leaf w => .leaf w
  | .split _ l _ => l

-- The degree-one sign of the first row in root2 is −1.
def flipFirst (rs : Rows) :=
  match rs with
  | [] => []
  | (k,x)::xs => (k, x + 2 * base)::xs

def swapAtSplit (xs : List ℤ) :=
  xs.take 85 ++ (xs.drop 85 |>.take 2).reverse ++ xs.drop 87

set_option maxHeartbeats 4000000 in
theorem badWeight : check2 (zeroFirst proof2) = false := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem missingBranch : check2 (justLeft proof2) = false := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem swappedColumns : ModCut.run (base^84 : ℤ).natAbs (2*base^52 : ℤ).natAbs
    proof2 (product root2) (swapAtSplit (inputs 53 31 1 root2 ++
      outputs (parity 9618207634146415600063739 53 31))) = false := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem badSign : check2 proof2 (flipFirst root2) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem missingCase : allCovered
    [root0,root1,root1,root3,root4,root5,root6,root7,root8,root9,root10,root11]
    52 [2,3,4,5,6,7,8,9] = false := by decide +kernel

theorem nonStrict : ModCut.run 17 0 (.leaf 1) 1 [1] = false := by decide +kernel
theorem outOfBounds : ModCut.run 17 0 (.split 1 (.leaf 1) (.leaf 1)) 3 [1] = false :=
  by decide +kernel

theorem boundary : (105 - 52 : ℕ) ≤ 53 ∧ ¬ (106 - 52 : ℕ) ≤ 53 := by decide
end Window.Controls
