import Edge
namespace FactorialCircuit

theorem fails_after_three : ¬ Nat.factorial 83868 ∣ third.value.natAbs :=
  obstruction third (m := 4409^19) (by decide +kernel) required_power small_check

theorem misses_next : ¬ Nat.factorial 83869 ∣ output.value.natAbs :=
  obstruction output (m := 83869) (by decide) (Nat.dvd_factorial (by decide) le_rfl) next_check

theorem verified_output : Available 3103 output.value ∧ 0 < output.value ∧
    Nat.factorial 83868 ∣ output.value.natAbs :=
  packageResult baseExpression modulus_pos main_mod nonzero_mod output_depth multiple
#print axioms fails_after_three
#print axioms misses_next
#print axioms verified_output
end FactorialCircuit
