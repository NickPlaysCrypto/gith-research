import Bitmap
namespace Sun.Compact
set_option maxHeartbeats 1000000
-- A seed at a gives 2^h exponents, with spacing r.
def grow (a r : ℕ) : ℕ → ℕ
  | 0 => 2^a
  | h+1 =>
    let old := grow a r h
    old ||| (old <<< (r * 2^h))

theorem grow_spec {a r h e : ℕ} (hit : (grow a r h).testBit e = true) :
    ∃ i : ℕ, e = a + r*i := by
  induction h generalizing e with
  | zero =>
    rw [grow, Nat.testBit_two_pow, decide_eq_true_eq] at hit
    exact ⟨0, by simpa using hit.symm⟩
  | succ h ih =>
    rw [grow, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with old | ⟨le, shifted⟩
    · exact ih old
    obtain ⟨i,hi⟩ := ih shifted
    exact ⟨i+2^h, by rw [Nat.mul_add]; omega⟩

-- A single modular period suffices for every member of this family.
theorem family {a r d : ℕ} (lo : 1 < d) (hi : d < 2^a - 5)
    (seed : 5 ≡ 2^a [MOD d]) (period : 1 ≡ 2^r [MOD d]) (i : ℕ) :
    ¬ Nat.Prime (2^(a+r*i) - 5) := by
  have bound : d < 2^(a+r*i)-5 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a (r*i))
    omega
  have congr : 5 ≡ 2^(a+r*i) [MOD d] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using seed.mul (period.pow i)
  have div := (Nat.modEq_iff_dvd' (by omega : 5 ≤ 2^(a+r*i))).mp congr
  intro hp
  have := (Nat.dvd_prime hp).mp div
  omega

def stripe (a r d : ℕ) : ℕ :=
  if 1 < d ∧ d < 2^a-5 ∧ 5 % d = 2^a % d ∧ 1 % d = 2^r % d then
    grow a r (if r = 0 then 0 else Nat.log2 ((232156-a)/r) + 1)
  else 0

theorem stripe_ok (a r d : ℕ) : Safe (stripe a r d) := by
  intro e hit
  unfold stripe at hit
  split at hit
  · rename_i h
    obtain ⟨i,rfl⟩ := grow_spec hit
    exact family h.1 h.2.1 h.2.2.1 h.2.2.2 i
  · simp at hit

-- Each 76-bit word stores an 18-bit start, an 18-bit period and a 40-bit divisor.
def entry (z : ℕ) : ℕ :=
  stripe (z % 262144) ((z >>> 18) % 262144) ((z >>> 36) % 1099511627776)

def block : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => entry z ||| block n (z >>> 76)

theorem block_ok (n z : ℕ) : Safe (block n z) := by
  induction n generalizing z with
  | zero => intro e h; simp [block] at h
  | succ n ih =>
    rw [block]
    exact combine (stripe_ok _ _ _) (ih _)

theorem retain {m b w : ℕ} (hm : Safe m)
    (cover : (m ||| w) &&& b = b) (e : ℕ) (h : b.testBit e = true)
    (hp : Nat.Prime (2^e-5)) : w.testBit e = true := by
  have h' := congrArg (fun x : ℕ => x.testBit e) cover
  simp only [Nat.testBit_and, Nat.testBit_or, h, Bool.and_true, Bool.or_eq_true] at h'
  exact h'.resolve_left (fun hm' => hm e hm' hp)
#print axioms family
#print axioms block_ok
end Sun.Compact
