import PrimeBand

namespace FactorialCircuit

theorem clean_multiplier {n k a : ℕ} (lt : k < n) (hit : n ∣ a*k.factorial)
    (clean : ¬n ∣ a) : ¬ Nat.Prime n := by
  intro prime
  exact (not_le_of_gt lt) (prime.dvd_factorial.mp ((prime.dvd_mul.mp hit).resolve_left clean))

-- Contamination is a real issue, even at a target of the same form.
example : Nat.Prime (2^4-5) ∧ 10 < 2^4-5 ∧
    (2^4-5) ∣ (11:ℕ)*Nat.factorial 10 := by decide +kernel

theorem proper_hit {n u : ℕ} (lo : 1 < Nat.gcd n u)
    (hi : Nat.gcd n u < n) : ¬ Nat.Prime n := by
  intro hp
  have := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n u)
  omega

-- A lower cover of small primes is sufficient for a primality test on misses.
theorem prime_on_miss {n k u : ℕ} (hn : 1 < n) (range : n < (k+1)^2)
    (cover : Covers 0 k u) (miss : Nat.gcd n u = 1) : Nat.Prime n := by
  by_contra h
  have pp := Nat.minFac_prime (by omega : n ≠ 1)
  have le : n.minFac ≤ k := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
    by_contra! gt
    have : (k+1)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left gt 2
    omega
  have dvd := Nat.dvd_gcd (Nat.minFac_dvd n) (cover n.minFac pp pp.pos le)
  rw [miss] at dvd
  exact pp.not_dvd_one dvd

theorem exact_test {n k : ℕ} (hn : 1 < n) (range : n < (k+1)^2)
    (small : k < n) : ¬ Nat.Prime n ↔ 1 < Nat.gcd n k.factorial := by
  constructor
  · intro comp
    have pos := Nat.gcd_pos_of_pos_left k.factorial (show 0 < n by omega)
    by_contra! le
    apply comp
    apply prime_on_miss hn range (u := k.factorial) _ (by omega)
    intro p _ hp hpk
    exact Nat.dvd_factorial hp hpk
  · intro big prime
    have gcd := Nat.coprime_iff_gcd_eq_one.mp
      (prime.coprime_iff_not_dvd.mpr (mt prime.dvd_factorial.mp (not_le_of_gt small)))
    omega

-- The exact square-root cutoff for even exponents has half the exponent.
theorem half_test (s : ℕ) (hs : 3 ≤ s) :
    ¬ Nat.Prime (2^(2*s)-5) ↔
      1 < Nat.gcd (2^(2*s)-5) (Nat.factorial (2^s-1)) := by
  have hp : 8 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  rw [Nat.mul_comm 2 s,pow_mul]
  have hsq : 8 * 2^s ≤ (2^s)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right (2^s) hp
  apply exact_test (by omega) _ (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^s)]
  omega

-- Separating prime support from multiplicities cannot improve this depth bound
-- when using a universal cover all the way up to the square-root cutoff.
theorem half_cover_depth {s d : ℕ} {x : ℤ} (hs : 11 ≤ s)
    (circuit : Available d x) (nz : x ≠ 0) (cover : Covers 0 (2^s-1) x.natAbs) :
    s ≤ d := by
  apply band_depth hs (b:=0) (by omega) circuit nz
  exact fun p hp pos le => cover p hp pos (by omega)

#print axioms clean_multiplier
#print axioms proper_hit
#print axioms prime_on_miss
#print axioms half_test
#print axioms half_cover_depth
end FactorialCircuit
