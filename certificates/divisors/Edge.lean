import Evaluation
import Cutoff
import Sound
import Finalize

namespace FactorialCircuit
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable def third : E := thirdSquare baseExpression
noncomputable def output : E := fourth baseExpression
theorem output_depth : output.depth = 3103 := by decide +kernel
#print axioms output_depth
theorem small_check : E.run (4409^19) third ≠ 0 := by decide +kernel
#print axioms small_check
theorem next_check : E.run 83869 output ≠ 0 := by decide +kernel
#print axioms next_check
end FactorialCircuit
