import Scope

namespace FactorialCircuit

-- Multiplicities in k! need at most k copies of a prime cover.
theorem lift_to_multiple {k u t : ℕ} (nz : u ≠ 0)
    (cover : Covers 0 k u) (ht : k ≤ t) : k.factorial ∣ u^t := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero _) (pow_ne_zero _ nz)]
  intro p hp
  by_cases le : p ≤ k
  · have pos := hp.factorization_pos_of_dvd nz (cover p hp hp.pos le)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact (Nat.factorization_factorial_le_div_pred hp k).trans
      ((Nat.div_le_self _ _).trans (ht.trans (Nat.le_mul_of_pos_right _ pos)))
  · rw [Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_factorial.mp le)]
    exact Nat.zero_le _

-- The circuit can do all amplification with h additional squarings.
theorem square_lift {d h : ℕ} {x : ℤ} (a : Available d x) :
    Available (d+h) (x^(2^h : ℕ)) := by
  induction h with
  | zero => simpa using a
  | succ h ih =>
    rw [pow_succ 2 h, Nat.mul_two, pow_add, ← Nat.add_assoc]
    exact .mul ih ih

theorem amplify {k d h : ℕ} {x : ℤ}
    (a : Available d x) (nz : x ≠ 0) (cover : Covers 0 k x.natAbs)
    (hk : k ≤ 2^h) :
    ∃ y : ℤ, Available (d+h) y ∧ y ≠ 0 ∧ k.factorial ∣ y.natAbs := by
  refine ⟨_,square_lift a,pow_ne_zero _ nz,?_⟩
  rw [Int.natAbs_pow]
  exact lift_to_multiple (Int.natAbs_ne_zero.mpr nz) cover hk

#print axioms lift_to_multiple
#print axioms amplify
end FactorialCircuit
