module
public import Kernel
public import Count

public section
namespace Sun

theorem fold {e : ℕ} (he : 69 < 2^e) (y : ℕ) :
    (y &&& (2^e-1)) + 5 * (y >>> e) ≡ y [MOD 2^e-5] := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have h : y % 2^e + 5 * (y / 2^e) + (2^e-5) * (y / 2^e) = y := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega), Nat.mod_add_div]
  exact (Nat.add_mul_mod_self_left (y % 2^e + 5 * (y / 2^e)) (2^e-5) (y/2^e)).symm.trans
    (congrArg (fun a => a % (2^e-5)) h)

def AtStep (e n x : ℕ) : Prop := x ≡ 2^(2^n) [MOD 2^e-5]

theorem step_ok {e n x : ℕ} (he : 69 < 2^e) (h : AtStep e n x) :
    AtStep e (n+1) (step e (2^e-1) x) := by
  unfold AtStep at *
  rw [pow_succ 2 n, Nat.pow_mul, pow_two]
  exact (fold he _).trans ((fold he (x*x)).trans (h.mul h))

theorem loop_ok {e n x : ℕ} (he : 69 < 2^e) (i : ℕ) (h : AtStep e n x) :
    AtStep e (n+2^i) (loop e (2^e-1) i x) := by
  induction i generalizing n x with
  | zero => simpa only [pow_zero, loop] using step_ok he h
  | succ i ih =>
    rw [loop, pow_succ, Nat.mul_two, ← Nat.add_assoc]
    exact ih (ih h)

theorem rep_ok {e n x : ℕ} (he : 69 < 2^e) (i : ℕ) (h : AtStep e n x) :
    AtStep e (n+i) (rep e (2^e-1) i x) := by
  induction i generalizing n x with
  | zero => exact h
  | succ i ih =>
    rw [rep, show n+i.succ=n+1+i by omega]
    exact ih (step_ok he h)

theorem test_ok {e n x : ℕ} (he : 69 < 2^e) (i : ℕ) (h : AtStep e n x) :
    AtStep e (n+128*i) (test e (2^e-1) i x) := by
  induction i generalizing n x with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, test] using h
  | succ i ih =>
    rw [test, show n+128*i.succ=n+2^7+128*i by omega]
    exact ih (loop_ok he 7 h)

theorem run_ok {e n x : ℕ} (he : 69 < 2^e) (h : Run e n x) : AtStep e n x := by
  induction h with
  | start => simp only [AtStep, pow_zero, pow_one, Nat.ModEq.refl]
  | @more i v w t _ eq ih =>
    rw [← eq, show i+t = i+t%128+128*(t/128) by omega]
    exact test_ok he (t/128) (rep_ok he (t%128) ih)

theorem prime_output {R : ℕ} (hR : 69 < R) (hp : Nat.Prime (R - 5)) :
    2 ^ R % (R - 5) = 64 := by
  have hc : Nat.Coprime 2 (R - 5) := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have eq : R = 6 + Nat.totient (R - 5) := by rw [Nat.totient_prime hp]; omega
  calc
    _ = 2 ^ (6 + Nat.totient (R - 5)) % (R-5) :=
      congrArg (fun a => 2 ^ a % (R-5)) eq
    _ = 2 ^ 6 % (R-5) := Nat.pow_add_totient_mod_eq (by omega) hc
    _ = 64 := Nat.mod_eq_of_lt (by change 64 < R - 5; omega)

theorem certify {e : ℕ} (w : Witness e) (h : 7 ≤ e) : Safe (2^e) := by
  have he : 69 < 2^e := lt_of_lt_of_le (by decide : 69 < 2^7) (Nat.pow_le_pow_right (by decide) h)
  obtain ⟨x,hx,ne⟩ := w
  apply single
  intro hp
  have eq : x % (2^e-5) = 2^(2^e) % (2^e-5) := run_ok he hx
  apply ne
  rw [eq, prime_output he hp]
#print axioms certify
end Sun
