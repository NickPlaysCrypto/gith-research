import Parity
namespace Window
set_option maxHeartbeats 4000000 in
theorem step84_9 : step 84 1 9 2422583247133816584929793 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_8 : step 84 2422583247133816584929793 8 15711313252266440258945793 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_7 : step 84 15711313252266440258945793 7 4376462289594817047872385 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_6 : step 84 4376462289594817047872385 6 9143607037891114642846657 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_5 : step 84 9143607037891114642846657 5 10858399722615997256159201 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_4 : step 84 10858399722615997256159201 4 13583640024275153228644593 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_3 : step 84 13583640024275153228644593 3 10175902701884262474549561 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_2 : step 84 10175902701884262474549561 2 9811975206905806591786253 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem step84_1 : step 84 9811975206905806591786253 1 9618207634146415600063739 = true := by decide +kernel
theorem odd53 : parity 9618207634146415600063739 53 31 = [53, 55, 58, 60, 66, 67, 68, 69, 71, 74, 76, 77, 78, 79, 80, 81, 82] := by decide +kernel
end Window
