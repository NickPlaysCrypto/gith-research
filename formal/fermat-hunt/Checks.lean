import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Fermat

/- Logical checks for the classical search. These statements do not assume
   that the external programs have computed any specific residue correctly. -/
namespace FermatHunt

def chain {q : ℕ} (a : ZMod q) : ℕ → ZMod q
  | 0 => a
  | n+1 => chain a n ^ 2

theorem closed {q : ℕ} (a : ZMod q) (m : ℕ) :
    chain a m = a ^ (2 ^ m) := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, ih, pow_succ (2 : ℕ), pow_mul]

theorem hit (q m : ℕ) :
    chain (2 : ZMod q) m = -1 ↔ q ∣ Nat.fermatNumber m := by
  rw [closed, eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff,
      Nat.fermatNumber, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

theorem composite {q m : ℕ} (lo : 1 < q) (hi : q < Nat.fermatNumber m)
    (h : chain (2 : ZMod q) m = -1) : ¬ (Nat.fermatNumber m).Prime :=
  Nat.not_prime_of_dvd_of_lt ((hit q m).mp h) lo hi

theorem terminal {q : ℕ} (a : ZMod q) {m n : ℕ} (lt : m < n)
    (h : chain a m = -1) : chain a n = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  clear lt
  induction d with
  | zero => simp [chain, h]
  | succ d ih => rw [← Nat.add_assoc, chain, ih, one_pow]

theorem pepin (m : ℕ) (h : chain (3 : ZMod (Nat.fermatNumber m)) (2 ^ m - 1) = -1) :
    (Nat.fermatNumber m).Prime := by
  rw [closed] at h
  exact Nat.pepin_primality m h

theorem strike {q p step : ℕ} (hp : 1 < p) (small : p < q)
    (start : p ∣ q) (i : ℕ) : ¬ (q + i * p * step).Prime := by
  apply Nat.not_prime_of_dvd_of_lt _ hp
  · exact lt_of_lt_of_le small (Nat.le_add_right _ _)
  · exact dvd_add start (dvd_mul_of_dvd_left (dvd_mul_left p i) step)

theorem f5_control : ¬ (Nat.fermatNumber 5).Prime := by
  apply composite (q := 641)
  · decide
  · decide
  · decide

-- Every index omitted between 33 and 51 has a known proper divisor.
-- Compare with F7 so the kernel need never expand the target Fm.
theorem from_small_hit {m q : ℕ} (hm : 7 ≤ m) (lo : 1 < q)
    (hi : q < Nat.fermatNumber 7) (h : chain (2 : ZMod q) m = -1) :
    ¬ (Nat.fermatNumber m).Prime :=
  composite lo (lt_of_lt_of_le hi (Nat.fermatNumber_mono hm)) h

set_option maxRecDepth 4096

theorem f36_control : ¬ (Nat.fermatNumber 36).Prime :=
  from_small_hit (q := 5 * 2^39 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f37_control : ¬ (Nat.fermatNumber 37).Prime :=
  from_small_hit (q := 1275438465 * 2^39 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f38_control : ¬ (Nat.fermatNumber 38).Prime :=
  from_small_hit (q := 3 * 2^41 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f39_control : ¬ (Nat.fermatNumber 39).Prime :=
  from_small_hit (q := 2864929972774011 * 2^41 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f40_control : ¬ (Nat.fermatNumber 40).Prime :=
  from_small_hit (q := 74327396788321657 * 2^42 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f42_control : ¬ (Nat.fermatNumber 42).Prime :=
  from_small_hit (q := 43485 * 2^45 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f43_control : ¬ (Nat.fermatNumber 43).Prime :=
  from_small_hit (q := 212675402445 * 2^45 + 1) (by decide) (by decide) (by decide) (by decide)

theorem f48_control : ¬ (Nat.fermatNumber 48).Prime :=
  from_small_hit (q := 2139543641769 * 2^50 + 1) (by decide) (by decide) (by decide) (by decide)

-- The two representations refer to a single candidate. The generator uses h = 1.
theorem joint_forms (x t y b h : ℤ)
    (he : 2*h*x = t^2*h^2 + 27*b^2 - y^2) :
    x^2 + (t*y)^2 = (x-h*t^2)^2 + 27*(t*b)^2 := by
  calc
    _ = (x-h*t^2)^2 + 27*(t*b)^2 +
        t^2 * (2*h*x - (t^2*h^2 + 27*b^2 - y^2)) := by ring
    _ = _ := by rw [he, sub_self, mul_zero, add_zero]

-- Given an actual nonzero cube root, exactly one factor of three suffices.
theorem cube_order {q : ℕ} [Fact q.Prime] (h3 : 3 ∣ q-1) (h9 : ¬ 9 ∣ q-1)
    {a : ZMod q} (ha : a ≠ 0) (hc : a^3 = 2) :
    ¬ 3 ∣ orderOf (2 : ZMod q) := by
  obtain ⟨d, hd⟩ := h3
  have hp : (2 : ZMod q) ^ d = 1 := by
    rw [← hc, ← pow_mul, ← hd]
    exact ZMod.pow_card_sub_one_eq_one ha
  intro h
  obtain ⟨k, hk⟩ := dvd_trans h (orderOf_dvd_of_pow_eq_one hp)
  apply h9
  exact ⟨k, by rw [hd, hk]; ring⟩

-- Three representations of one integer from the same four coordinates.
theorem torus_norms (a b c d : ℤ) :
    (a^2-b^2-3*c^2+3*d^2)^2 + (2*(a*b-3*c*d))^2 =
      (a^2+b^2-3*(c^2+d^2))^2 + 3*(2*(a*d-b*c))^2 ∧
    (a^2-b^2-3*c^2+3*d^2)^2 + (2*(a*b-3*c*d))^2 =
      (a^2+b^2+3*(c^2+d^2))^2 - 12*(a*c+b*d)^2 := by
  constructor <;> ring

-- The real quadratic unit fixes the actual point, even before normalization.
theorem torus_unit (a b c d : ℤ) :
    let u := 2*a+3*c
    let v := 2*b+3*d
    let w := a+2*c
    let z := b+2*d
    u^2-v^2-3*w^2+3*z^2 = a^2-b^2-3*c^2+3*d^2 ∧
      u*v-3*w*z = a*b-3*c*d ∧
      u^2+v^2-3*(w^2+z^2) = a^2+b^2-3*(c^2+d^2) ∧
      u*z-v*w = a*d-b*c := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

-- With H = 2^18, all the displayed higher terms vanish modulo 2^37.
theorem torus_expansion (M P H L D S T : ℤ) :
    (M + 2*H*L + H^2*D)^2 - 12*(P + H*S + H^2*T)^2 =
      M^2 - 12*P^2 + 4*H*(M*L-6*P*S) +
      2*H^2*(M*D+2*L^2-12*P*T-6*S^2) +
      4*H^3*(L*D-6*S*T) + H^4*(D^2-12*T^2) := by
  ring

end FermatHunt
