import Cases
import Prefix
namespace Window
def known : List Rows :=
  [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem covered : allCovered known 52 [2,3,4,5,6,7,8,9] = true := by decide +kernel

end Window
