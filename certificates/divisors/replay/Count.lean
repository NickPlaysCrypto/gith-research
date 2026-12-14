module
public import Mathlib.NumberTheory.PowModTotient

@[expose] public section
namespace Sun

-- Starting at d, try at most fuel consecutive divisors.
def mf (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | i+1, d => if n < d*d then n else if n % d = 0 then d else mf n i (d+1)

theorem large {n d : ℕ} (hn : 0 < n) (hd : d ≤ n.minFac) (lt : n < d*d) :
    n = n.minFac := by
  by_cases h : Nat.Prime n
  · exact h.minFac_eq.symm
  have h1 := Nat.minFac_sq_le_self hn h
  rw [pow_two] at h1
  exact (not_lt_of_ge (le_trans (Nat.mul_le_mul hd hd) h1) lt).elim

theorem mf_ok {n : ℕ} (hn : 1 < n) (i d : ℕ) (hd : 2 ≤ d)
    (hlo : d ≤ n.minFac) (hhi : n < (d+i)*(d+i)) : mf n i d = n.minFac := by
  induction i generalizing d with
  | zero => exact large (n := n) (d := d) (Nat.zero_lt_of_lt hn) hlo hhi
  | succ i ih =>
    rw [mf]
    split
    · exact large (n := n) (d := d) (Nat.zero_lt_of_lt hn) hlo ‹_›
    split
    · exact le_antisymm hlo (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero ‹_›))
    · rename_i nd
      have ne : d ≠ n.minFac := by
        intro eq
        apply nd
        rw [eq]
        exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      exact ih (d+1) (by omega) (by omega) (by rw [show d+1+i = d+i.succ by omega]; exact hhi)

def ph : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, n =>
    if n < 2 then 1 else
    let p := mf n 481 2
    let q := n / p
    (if q % p = 0 then p else p-1) * ph i q

theorem ph_ok (i n : ℕ) (hn : 0 < n) (hb : n < 232185) (hi : n < 2^i) :
    ph i n = n.totient := by
  induction i generalizing n with
  | zero => simp at hi; omega
  | succ i ih =>
    rw [ph]
    split
    · rw [show n=1 by omega, Nat.totient_one]
    have hp := Nat.minFac_prime (n := n) (by omega)
    have htwo := hp.two_le
    rw [mf_ok (by omega : 1 < n) 481 2 (by decide) htwo (by omega)]
    let p := n.minFac
    let q := n/p
    have he : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hq : 0 < q := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have lt : q < n := Nat.div_lt_self hn htwo
    have hbound : q < 2^i := by
      have hmul : 2 * q ≤ n := (Nat.mul_le_mul_right q htwo).trans he.le
      rw [pow_succ] at hi
      omega
    change (if q % p = 0 then p else p-1) * ph i q = n.totient
    rw [ih q hq (by omega) hbound]
    split
    · rename_i hd
      exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd)).symm.trans
        (congrArg Nat.totient he)
    · rename_i nd
      have hnd : ¬ p ∣ q := fun h => nd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.totient_mul_of_prime_of_not_dvd hp hnd).symm.trans (congrArg Nat.totient he)

def mark (bits k : ℕ) : Bool :=
  let s := 4 * ph 18 k + ph 18 (232185-k)
  if s % 4 = 0 then bits.testBit (s/4) else true

def scan (bits a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => mark bits (a+i) && scan bits a i

def Range (bits a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → mark bits k = true

theorem scan_range {bits a i : ℕ} (h : scan bits a i = true) : Range bits a (a+i) := by
  induction i with
  | zero => intro k h1 h2; omega
  | succ i ih =>
    rw [scan, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases he : k = a+i
    · exact he.symm ▸ h.1
    · exact ih h.2 k h1 (by omega)

theorem join {bits a b c : ℕ} (h : Range bits a b) (g : Range bits b c) : Range bits a c := by
  intro k hk hl
  by_cases h' : k < b
  · exact h k hk h'
  · exact g k (by omega) hl

def Safe (bits : ℕ) : Prop :=
  ∀ e : ℕ, bits.testBit e = true → ¬ Nat.Prime (2^e-5)

theorem combine {m n : ℕ} (h : Safe m) (g : Safe n) : Safe (m ||| n) := by
  intro e t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  exact t.elim (h e) (g e)

theorem single {e : ℕ} (h : ¬ Nat.Prime (2^e-5)) : Safe (2^e) := by
  intro k hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  exact hk ▸ h

theorem conclude {bits : ℕ} (safe : Safe bits) (covered : Range bits 1 232185) :
    ¬ (∀ n : ℕ, 10 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime) := by
  intro claim
  obtain ⟨k,m,e,hk,hm,hs,he,hp⟩ := claim 232185 (by decide)
  have h := covered k hk (by omega)
  unfold mark at h
  rw [show 232185 - k = m by omega, ph_ok 18 k hk (by omega) (by omega),
    ph_ok 18 m hm (by omega) (by omega), he] at h
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  exact safe e h hp
end Sun
