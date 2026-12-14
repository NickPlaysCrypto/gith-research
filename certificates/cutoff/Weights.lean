import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

namespace Cut
def edge (d : ℕ) := 27*d/10
def shift (d : ℕ) := (4*d-edge d)/3
def W (d n q : ℕ) := 4^q * (n-q).choose (d-q)
def fastW (d n q : ℕ) := 4^q *
  ((n-q).factorial / ((d-q).factorial * ((n-q)-(d-q)).factorial))

theorem fast (d n q : ℕ) (h : d ≤ n) : W d n q = fastW d n q := by
  unfold W fastW
  rw [Nat.choose_eq_factorial_div_factorial (by omega : d-q ≤ n-q)]

theorem block_le (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m+n).choose (a+b) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (a,b) ∈ Finset.antidiagonal (a+b) from
    Finset.mem_antidiagonal.mpr rfl)

theorem combine (d n q a b c : ℕ) (hn : d ≤ n) (hq : q ≤ d) (hb : a ≤ b) (hc : c ≤ a) :
    W d n q * W a b c ≤ W (d+a) (n+b) (q+c) := by
  unfold W
  rw [show n+b-(q+c) = n-q+(b-c) by omega,
    show d+a-(q+c) = d-q+(a-c) by omega, pow_add]
  rw [mul_mul_mul_comm (4^q) _ (4^c) _]
  exact Nat.mul_le_mul_left _ (block_le ..)

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem jump : 2^2970 ≤ W 1100 2970 476 := by
  apply le_trans _ (fast 1100 2970 476 (by decide)).symm.le
  decide +kernel

def check (d : ℕ) : Bool :=
  decide (2^(edge d) < 4 * fastW d (edge d) (shift d))

theorem initial : ((List.range 1100).all fun i => check (i+591)) = true := by
  decide +kernel

theorem tail (d : ℕ) (hd : 591 ≤ d) :
    ∃ q, q < d ∧ 2^(edge d) < 4 * W d (edge d) q := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 1691
    · refine ⟨shift d, by unfold shift edge; omega, ?_⟩
      have h₁ := List.all_eq_true.mp initial (d-591) (List.mem_range.mpr (by omega))
      change check (d-591+591) = true at h₁
      rw [Nat.sub_add_cancel hd] at h₁
      rw [fast _ _ _ (by unfold edge; omega)]
      exact of_decide_eq_true h₁
    · obtain ⟨q,hq,hW⟩ := ih (d-1100) (by omega) (by omega)
      refine ⟨q+476, by omega, ?_⟩
      have e : edge d = edge (d-1100)+2970 := by unfold edge; omega
      have grow := combine (d-1100) (edge (d-1100)) q 1100 2970 476 (by unfold edge; omega) hq.le (by decide) (by decide)
      rw [show d-1100+1100 = d by omega, ← e] at grow
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 4 grow)
      conv => lhs; rw [e, pow_add]
      rw [← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hW (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^2970)) (Nat.mul_le_mul_left _ jump)

#print axioms tail
end Cut
