import Order
namespace ShortOrder

theorem reduce_exponent {n x r : ℕ} (hn : 1 < n)
    (cycle : x^r % n = 1) (t : ℕ) : x^t % n = x^(t%r) % n := by
  calc
    _ = x ^ (t%r + r*(t/r)) % n := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ r), cycle, one_pow,
        Nat.mod_eq_of_lt hn, mul_one, Nat.mod_mod]

-- If x^(p-1) is 1 modulo n for every prime p dividing n, so is x^(n-1).
theorem lift_all {n x : ℕ} (hn : 1 < n)
    (lift : ∀ p, Nat.Prime p → p ∣ n → x^(p-1) % n = 1)
    (m : ℕ) (pos : 0 < m) (dv : m ∣ n) : x^(m-1) % n = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 1
    · rw [hm,Nat.sub_self,pow_zero,Nat.mod_eq_of_lt hn]
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hm
    have main := lift p hp (dvd_trans hdiv dv)
    obtain ⟨b, hb⟩ := hdiv
    have bp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ pos : 0 < p*b)
    have lt : b < m := by
      rw [hb]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt bp
    have rest := ih b lt bp (dvd_trans (by rw [hb]; exact dvd_mul_left _ _) dv)
    have hp1 := hp.one_lt
    have eq : m-1 = p-1+(b-1)*p := by
      rw [hb, Nat.sub_mul, one_mul, Nat.mul_comm b p]
      have := Nat.mul_le_mul_left p (show 1 ≤ b from bp)
      rw [mul_one] at this
      omega
    rw [eq,pow_add,pow_mul,Nat.mul_mod,main,Nat.pow_mod (x^(b-1)),rest,
      one_pow,Nat.mod_eq_of_lt hn,one_mul,Nat.mod_eq_of_lt hn]

-- A working short-cycle witness always gives a factor by testing k < r.
theorem extract {n x r : ℕ} (hn : 1 < n) (hx : 0 < x) (hr : 0 < r)
    (cycle : x^r % n = 1) (bad : x^((n-1)%r) % n ≠ 1) :
    ∃ k < r, 1 < Nat.gcd (x^k-1) n ∧ Nat.gcd (x^k-1) n < n := by
  by_contra none
  apply bad
  rw [← reduce_exponent hn cycle]
  refine lift_all hn ?_ n (by omega) (dvd_refl _)
  intro p hp hd
  have hp1 := hp.one_lt
  have cycP : x^r % p = 1 := by
    rw [← Nat.mod_mod_of_dvd (x^r) hd, cycle, Nat.mod_eq_of_lt hp1]
  have cop : x.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rw [Nat.pow_mod,Nat.mod_eq_zero_of_dvd h,zero_pow (by omega : r ≠ 0)] at cycP
    simp at cycP
  have hpow := Nat.pow_totient_mod_eq_one hp1 cop
  rw [Nat.totient_prime hp,reduce_exponent hp1 cycP] at hpow
  let k := (p-1)%r
  have low : 1 ≤ x^k := Nat.one_le_pow k x hx
  have ps : p ∣ x^k-1 := (Nat.modEq_iff_dvd' low).mp
    (by show 1%p = x^k%p; rw [Nat.mod_eq_of_lt hp1]; exact hpow.symm)
  let g := Nat.gcd (x^k-1) n
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have gt : 1 < g := hp1.trans_le (Nat.le_of_dvd gpos (Nat.dvd_gcd ps hd))
  have ge : g = n := by
    have le : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    exact le_antisymm le (le_of_not_gt (fun lt => none ⟨k,Nat.mod_lt _ hr,gt,lt⟩))
  have dv : n ∣ x^k-1 := ge ▸ (show g ∣ x^k-1 from Nat.gcd_dvd_left _ _)
  rw [reduce_exponent hn cycle]
  exact Eq.trans (show x^k % n = 1 % n from ((Nat.modEq_iff_dvd' low).mpr dv).symm) (Nat.mod_eq_of_lt hn)
#print axioms extract
end ShortOrder
