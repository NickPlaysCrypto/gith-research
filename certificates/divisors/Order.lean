import Mathlib.NumberTheory.PowModTotient

namespace ShortOrder

-- The exponent r need not be prime, minimal, or coprime to n-1.
theorem obstruction {n x r : ℕ} (lo : 1 < x) (hi : x < n)
    (cycle : x ^ r % n = 1) (bad : x ^ ((n-1) % r) % n ≠ 1) :
    ¬ Nat.Prime n := by
  intro hp
  have hn : 1 < n := hp.one_lt
  have hcop : x.Coprime n := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd (by omega) hd)
  have hf := Nat.pow_totient_mod_eq_one hn hcop
  rw [Nat.totient_prime hp] at hf
  have step : x ^ (n-1) % n = x ^ ((n-1) % r) % n := by
    calc
      _ = x ^ ((n-1)%r + r*((n-1)/r)) % n := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ r), cycle, one_pow,
          Nat.mod_eq_of_lt hn, mul_one, Nat.mod_mod]
  exact bad (step.symm.trans hf)

-- Binary powering inside the kernel, only at short exponents.
def red (n x : ℕ) : ℕ → ℕ
  | 0 => 1 % n
  | k+1 =>
    let y := red n x ((k+1)/2)
    let z := (y*y) % n
    if (k+1)%2 = 0 then z else (z*x) % n
termination_by i => i

theorem red_ok (n x i : ℕ) : red n x i = x^i % n := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [red, pow_zero]
    | succ k =>
      rw [red, ih _ (by omega)]
      rw [← Nat.mul_mod, ← pow_two, ← pow_mul]
      split
      · congr 2; omega
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 2; omega

theorem witness {n x r : ℕ} (lo : 1 < x) (hi : x < n)
    (cycle : red n x r = 1) (bad : red n x ((n-1) % r) ≠ 1) :
    ¬ Nat.Prime n := by
  rw [red_ok] at cycle bad
  exact obstruction lo hi cycle bad

#print axioms witness
end ShortOrder
