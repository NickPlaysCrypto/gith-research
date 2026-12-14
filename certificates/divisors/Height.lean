import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Nat.Prime.Factorial

namespace FactorialCircuit

-- A depth budget for circuits with reuse. Every line of an SLP after at most
-- d gates belongs to this relation: both inputs are earlier available values.
inductive Available : ℕ → ℤ → Prop
  | one : Available 0 1
  | two : Available 0 2
  | keep {d x} : Available d x → Available (d+1) x
  | add {d x y} : Available d x → Available d y → Available (d+1) (x+y)
  | sub {d x y} : Available d x → Available d y → Available (d+1) (x-y)
  | mul {d x y} : Available d x → Available d y → Available (d+1) (x*y)

def cap (d : ℕ) : ℕ := 2^(2^d)

theorem cap_ge (d : ℕ) : 2 ≤ cap d := by
  exact Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.two_pow_pos d))

theorem cap_succ (d : ℕ) : cap (d+1) = cap d * cap d := by
  unfold cap
  rw [pow_succ 2 d,Nat.mul_two,pow_add]

theorem cap_add (d : ℕ) : cap d + cap d ≤ cap (d+1) := by
  rw [cap_succ,← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (cap_ge d)

theorem bound {d : ℕ} {x : ℤ} (h : Available d x) : x.natAbs ≤ cap d := by
  induction h with
  | one => decide
  | two => decide
  | @keep d z _ ih => exact ih.trans ((Nat.le_add_right _ _).trans (cap_add d))
  | @add d x y _ _ hx hy =>
      exact (Int.natAbs_add_le x y).trans ((Nat.add_le_add hx hy).trans (cap_add d))
  | @sub d x y _ _ hx hy =>
      exact (Int.natAbs_sub_le x y).trans ((Nat.add_le_add hx hy).trans (cap_add d))
  | @mul d x y _ _ hx hy =>
      rw [Int.natAbs_mul,cap_succ]
      exact Nat.mul_le_mul hx hy

-- Attainment by repeated squaring shows why mere growth cannot give more.
theorem attain (d : ℕ) : Available d (cap d : ℤ) := by
  induction d with
  | zero => exact .two
  | succ d ih => rw [cap_succ,Nat.cast_mul]; exact .mul ih ih

theorem block_lower (u v : ℕ) : (u+1)^v ≤ (u+v).factorial := by
  have h : (u+1)^v ≤ (u+1).ascFactorial v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.ascFactorial_succ,pow_succ',Nat.add_assoc u 1 v]
      exact Nat.mul_le_mul (by omega) ih
  rw [← Nat.factorial_mul_ascFactorial]
  exact h.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))

-- The last 2^(s-2) entries are each at least 2^(s-1).
theorem factorial_lower {s k : ℕ} (hs : 5 ≤ s) (hk : 2^s - 6 ≤ k) :
    2^((s-1)*2^(s-2)) ≤ k.factorial := by
  have low : 6 ≤ 2^(s-2) := le_trans (by decide : 6 ≤ 2^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have eq1 : 2^(s-1) = 2^(s-2)*2 := by
    rw [← pow_succ,show s-2+1=s-1 by omega]
  have eq2 : 2^s = 2^(s-1)*2 := by
    rw [← pow_succ,show s-1+1=s by omega]
  have enough : 2^(s-1)+2^(s-2) ≤ k := by omega
  rw [Nat.pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    ((block_lower _ _).trans (Nat.factorial_le enough))

-- Valid for multiples of either sign, except the vacuous output zero.
theorem depth_lower {s k d : ℕ} {x : ℤ}
    (hs : 5 ≤ s) (hk : 2^s - 6 ≤ k)
    (circuit : Available d x) (nz : x ≠ 0) (multiple : k.factorial ∣ x.natAbs) :
    (s-2) + (s-1).log2 ≤ d := by
  have h := (factorial_lower hs hk).trans
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) multiple).trans (bound circuit))
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega : s-1 ≠ 0))).trans h'

#print axioms bound
#print axioms attain
#print axioms depth_lower
end FactorialCircuit
