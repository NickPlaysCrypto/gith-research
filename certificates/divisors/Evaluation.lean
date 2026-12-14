import Expression
namespace FactorialCircuit
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem depth_eq : E.depth baseExpression = 3099 := by decide +kernel
#print axioms depth_eq
theorem nonzero_mod : E.run 83869 baseExpression = 66767 := by decide +kernel
#print axioms nonzero_mod
theorem main_mod : E.run modulus baseExpression = 0 := by decide +kernel
#print axioms main_mod
end FactorialCircuit
