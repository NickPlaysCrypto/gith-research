import Second
namespace GroupCutoff.Strategy.Next
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def closed : List (ℕ × ℕ) := [(20, 54), (23, 62), (26, 70), (30, 81), (33, 89), (36, 97), (39, 105), (40, 108), (42, 113), (43, 116), (46, 124), (49, 132)]
theorem covers : (exceptions.filter fun x => decide (460*x.1 ≤ 171*x.2 ∧
    (x.1 < 50 ∨ 171*x.2 < 460*x.1))) = closed := by
  decide +kernel
end GroupCutoff.Strategy.Next
