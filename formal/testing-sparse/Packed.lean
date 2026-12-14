import Sparse
open Finset
namespace GroupCutoff.Strategy.Sparse

/-- One bit every 16 places. The gaps make column sums carry-free. -/
def grid (m : ℕ) := ((1 <<< (16*m)) - 1) / 65535
def bit (x i : ℕ) := x.testBit (16*i)
def score (m x : ℕ) := (x &&& grid m) % 65535

theorem radix (m : ℕ) : 65535 * grid m + 1 = 65536^m := by
  unfold grid
  rw [Nat.one_shiftLeft,pow_mul,show 2^16 = (65536:ℕ) by decide]
  have k : 65536^m % 65535 = 1 := by
    rw [Nat.pow_mod,show 65536 % 65535 = 1 by decide,one_pow]; decide
  have := Nat.mod_add_div (65536^m) 65535
  omega

theorem grid_succ (m : ℕ) : grid (m+1) = 1 + 65536 * grid m := by
  have a := radix m
  have b := radix (m+1)
  rw [pow_succ] at b
  omega

theorem grid_bit (m i : ℕ) : bit (grid m) i = decide (i < m) := by
  induction m generalizing i with
  | zero => simp [bit,grid]
  | succ m ih =>
    rw [grid_succ]
    cases i with
    | zero => simp [bit,Nat.testBit_zero,Nat.add_mod]; omega
    | succ i =>
      have e : (1 + 65536 * grid m) / 2^16 = grid m := by norm_num; omega
      rw [bit,Nat.mul_succ,← Nat.testBit_div_two_pow,e,show (grid m).testBit (16*i) =
        decide (i < m) from ih i]
      simp

def mass (m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range m, 65536^i * f i

theorem mass_succ (m : ℕ) (f : ℕ → ℕ) :
    mass (m+1) f = f 0 + 65536 * mass m (fun i => f (i+1)) := by
  unfold mass
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

theorem same_digits {m : ℕ} {f g : ℕ → ℕ}
    (a : ∀ i, f i < 65536) (b : ∀ i, g i < 65536) (eq : mass m f = mass m g) :
    ∀ i < m, f i = g i := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    rw [mass_succ,mass_succ] at eq
    have v := a 0
    have w := b 0
    intro i le
    cases i with
    | zero => omega
    | succ j => exact ih (fun i => a (i+1)) (fun i => b (i+1)) (by omega) j (by omega)

theorem mask_low (x y : ℕ) : (x &&& y) % 65536 = x % 65536 &&& y % 65536 := by
  change (x &&& y) % 2^16 = x % 2^16 &&& y % 2^16
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and]
  by_cases h : i < 16 <;> simp [h]

theorem mask_high (x y : ℕ) : (x &&& y) / 65536 = x / 65536 &&& y / 65536 := by
  change (x &&& y) / 2^16 = x / 2^16 &&& y / 2^16
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two_pow,Nat.testBit_and]

theorem pack (m x : ℕ) :
    x &&& grid m = mass m (fun i => if bit x i then 1 else 0) := by
  induction m generalizing x with
  | zero => simp [mass,grid]
  | succ m ih =>
    rw [mass_succ,grid_succ,← Nat.mod_add_div (x &&& (1 + 65536 * grid m)) 65536,
      mask_low,mask_high,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
      show 1 % 65536 = 1 by decide,show 1 / 65536 = 0 by decide,zero_add,ih]
    have a : x % 65536 &&& 1 = (if bit x 0 then 1 else 0) := by
      rw [show x % 65536 &&& 1 = x % 65536 % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1]
      rw [bit,Nat.mul_zero,Nat.testBit_zero]; split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [a]
    have e (i : ℕ) : bit (x/65536) i = bit x (i+1) := by
      change (x / 2^16).testBit (16*i) = x.testBit (16*(i+1))
      rw [Nat.testBit_div_two_pow,Nat.mul_succ]
    simp only [e]

theorem constant_mass (m d : ℕ) : mass m (fun _ => d) = grid m * d := by
  induction m with
  | zero => simp [mass,grid]
  | succ m ih =>
    rw [mass_succ,ih,grid_succ,add_mul,one_mul,mul_assoc]

theorem score_bound (m x : ℕ) :
    score m x ≤ ((range m).filter fun i => bit x i = true).card := by
  rw [score,pack,mass,sum_nat_mod,card_filter]
  apply le_trans (Nat.mod_le ..)
  apply sum_le_sum
  intro i _
  split
  · rw [mul_one,Nat.pow_mod,show 65536 % 65535 = 1 by decide,one_pow]
    decide
  · simp

end GroupCutoff.Strategy.Sparse
