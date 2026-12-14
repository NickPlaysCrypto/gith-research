import Expression
namespace FactorialCircuit
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem modulus_pos : 2 < modulus := by decide +kernel
theorem multiple : Nat.factorial 83868 ∣ modulus^16 := by
  rw [Nat.factorial_eq_factorialBinarySplitting, Nat.dvd_iff_mod_eq_zero]
  decide +kernel
theorem required_power : 4409^19 ∣ Nat.factorial 83868 := by
  rw [Nat.factorial_eq_factorialBinarySplitting, Nat.dvd_iff_mod_eq_zero]
  decide +kernel
#print axioms multiple
#print axioms required_power
end FactorialCircuit
