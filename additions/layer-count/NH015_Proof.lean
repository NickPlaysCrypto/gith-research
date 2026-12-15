import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem ambiguous_loss {n : ℕ} (a b d : Fin n → ℝ)
    (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1)
    (apart : ∀ i, a i = 0 ∨ b i = 0) :
    1 ≤ ∑ i, |a i - d i| ∨ 1 ≤ ∑ i, |b i - d i| := by
  have point : ∀ i, a i + b i ≤ |a i - d i| + |b i - d i| := by
    intro i
    rcases apart i with h | h
    · linarith [neg_le_abs (a i - d i), le_abs_self (b i - d i)]
    · linarith [le_abs_self (a i - d i), neg_le_abs (b i - d i)]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ha, hb] at bound
  by_cases h : 1 ≤ ∑ i, |a i - d i|
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem proper_rate_secant (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+l)/(1+3*a) - (b+l)/(1+3*b) =
    (a-b)*(1-3*l)/((1+3*a)*(1+3*b)) := by
  have h : 0 < 1+3*a := by linarith
  have k : 0 < 1+3*b := by linarith
  apply (eq_div_iff (ne_of_gt (mul_pos h k))).2
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt h),
      mul_comm (1+3*a) (1+3*b), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt k)]
  ring

theorem optical_stress (P K F V X Y S : ℝ) (radial : F = 1-2*X-Y)
    (angle : P*(1-V) = 1) (optical : K^2*F = P^2)
    (eqn : S = 2*(F*V-X+Y)) :
    K^2*(1-3*Y+S) = 3*P^2-2*P := by
  rw [eqn]
  have h : 1-3*Y+2*(F*V-X+Y) = F*(1+2*V) := by linarith
  rw [h, ← mul_assoc, optical]
  linear_combination -2*P*angle

theorem physical_root (a b s : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 3*a^2-2*a = s) (g : 3*b^2-2*b = s) : a = b := by
  have eq : (a-b)*(3*(a+b)-2) = 0 := by linear_combination h-g
  have hp : 0 < 3*(a+b)-2 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (ne_of_gt hp))

theorem clock_ratio_condition (p q c : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : 3*p^2 - 2*p - (3*q^2 - 2*q) = c) : 4*|p-q| ≤ |c| := by
  have eq : c = (p-q)*(3*(p+q)-2) := by linear_combination -h
  have hs : 4 ≤ 3*(p+q)-2 := by linarith
  rw [eq, abs_mul, abs_of_pos (show 0 < 3*(p+q)-2 by linarith), mul_comm 4]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

end PhysicsLab.NestedHorizons
