import Order

namespace ShortOrder
-- Any n congruent to 2 modulo 3 has a prime divisor congruent to 2 modulo 3.
theorem prime_two {n : ℕ} (hn : n % 3 = 2) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,hd,h2⟩
    obtain ⟨m,hm⟩ := hd
    have eq : (p % 3) * (m % 3) % 3 = 2 := by rw [← Nat.mul_mod, ← hm, hn]
    have h1 : p % 3 = 1 := by
      by_contra ne
      rw [show p % 3 = 0 by omega, zero_mul] at eq
      contradiction
    rw [h1,one_mul,Nat.mod_mod] at eq
    have lt : m < n := by
      rw [hm]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < m)
    obtain ⟨q,hq,hdiv,hmod⟩ := ih m lt eq
    exact ⟨q,hq,by rw [hm]; exact dvd_mul_of_dvd_right hdiv p,hmod⟩

theorem cube_exposes {n x : ℕ} (hn : n%3 = 2) (hx : 1 < x) (hi : x < n)
    (h : x^3 % n = 1) : 1 < Nat.gcd (x-1) n ∧ Nat.gcd (x-1) n < n := by
  obtain ⟨p,hp,hd,h2⟩ := prime_two hn
  have hp1 := hp.one_lt
  have cyc : x^3 % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (x^3) hd,h,Nat.mod_eq_of_lt hp1]
  have hx1 : x%p = 1 := by
    by_contra hne
    have h0 : x%p ≠ 0 := by
      intro he
      rw [Nat.pow_mod,he] at cyc
      simp at cyc
    have hpow : (x%p)^3 % p = 1 := by rwa [← Nat.pow_mod]
    apply obstruction (x:=x%p) (r:=3) (by omega) (Nat.mod_lt _ hp.pos) hpow _ hp
    rw [show (p-1)%3=1 by omega,pow_one,Nat.mod_mod]
    exact hne
  have hsub : p ∣ x-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp
    (by show 1%p = x%p; rw [hx1,Nat.mod_eq_of_lt hp1])
  have pos : 0 < Nat.gcd (x-1) n := Nat.gcd_pos_of_pos_right _ (by omega)
  exact ⟨hp1.trans_le (Nat.le_of_dvd pos (Nat.dvd_gcd hsub hd)),
    lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < x-1) (Nat.gcd_dvd_left _ _)) (by omega)⟩
#print axioms cube_exposes
end ShortOrder
