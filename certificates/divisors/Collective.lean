import Verified
import Scope

namespace FactorialCircuit
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def selected : List ℕ := [19376, 22140, 22900, 29432, 29520, 30948, 33600, 35428, 43032, 51080, 55812, 56178, 56738, 79280, 82346, 90816, 91192, 91476, 111932, 112988, 113592, 131166, 134240, 146028, 146152, 151686, 156860, 160512, 169998, 190810, 213518]
def pool : ℕ := 0x263b1e24f4109de6532191fa7212e9a5ceab2b8daf13932e10e51d946424ba3240cd1887e411d78582617bfb0fb4276a9348045731ed3ddc07bae9f8157a8bac0039c412ae7117441e6047cd4c4bb905117a13681bd5b92604a2e4acf9b890e77733e35fc2d77d42b5d17df1ad2002667bced47c3e26eee9838fc4af68c9567a2badd2e5dede46f48514e800234eeaed0b3aa3fde001f5c4983358c3e1

def meets (d e : ℕ) : Bool :=
  decide (d < 2^e - 5) && decide (1 < Nat.gcd (2^e - 5) d)

theorem pool_from_circuit : pool ∣ baseExpression.value.natAbs :=
  (baseExpression.divides_iff (by decide +kernel : 2 < pool)).mpr (by decide +kernel)

theorem all_meet : selected.all (meets pool) = true := by decide +kernel

theorem collective {l : List ℕ} {d : ℕ} (hd : 0 < d) (ok : l.all (meets d) = true) :
    ∀ e ∈ l, ¬ Nat.Prime (2^e - 5) := by
  intro e he
  have h := List.all_eq_true.mp ok e he
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq] at h
  exact proper_hit h.2 ((Nat.gcd_le_right _ hd).trans_lt h.1)

theorem all_composite : ∀ e ∈ selected, ¬ Nat.Prime (2^e - 5) :=
  collective (d := pool) (by decide +kernel) all_meet
#print axioms pool_from_circuit
#print axioms all_meet
#print axioms all_composite
end FactorialCircuit
