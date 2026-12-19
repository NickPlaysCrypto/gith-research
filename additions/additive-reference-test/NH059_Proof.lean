import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

namespace PhysicsLab.NestedHorizons

theorem diamond_edge_reversal (a : ℕ → ℝ) (first second : ℕ → ℝ)
    (n : ℕ) (nz : ∀ i < n, a i ≠ 0)
    (law : ∀ i < n, first (i+1) - second (i+1) = a i * (first i - second i))
    (matched : first n = second n) :
    ∀ j ≤ n, first j = second j := by
  induction n with
  | zero =>
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, matched]
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt | eq
    · have step := law n (Nat.lt_succ_self n)
      rw [matched, sub_self] at step
      have prev := sub_eq_zero.mp
        ((mul_eq_zero.mp step.symm).resolve_left (nz n (Nat.lt_succ_self n)))
      exact ih (fun i hi => nz i (Nat.lt_succ_of_lt hi))
        (fun i hi => law i (Nat.lt_succ_of_lt hi)) prev j (Nat.le_of_lt_succ lt)
    · rw [eq, matched]

theorem terminal_to_initial_compensation {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (A B : Y →+ Y) (inv : Y →+ Y)
    (right : Function.RightInverse inv B) (f g : X →+ Y) :
    ∃ h : X →+ Y, ∀ x y, g x + B (h x + inv (A y)) = f x + A y := by
  refine ⟨inv.comp (f - g), ?_⟩
  intro x y
  change g x + B (inv (f x - g x) + inv (A y)) = f x + A y
  rw [map_add, right (f x - g x), right (A y)]
  abel

theorem archive_tolerance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (e : ℝ) :
    (∃ z : E, ‖x-z‖ ≤ e ∧ ‖y-z‖ ≤ e) ↔ ‖x-y‖ ≤ 2*e := by
  constructor
  · rintro ⟨z,h,k⟩
    have q := norm_sub_le (x-z) (y-z)
    rw [sub_sub_sub_cancel_right] at q
    linarith
  · intro h
    refine ⟨(1/2 : ℝ) • (x+y), ?_, ?_⟩
    · rw [show x - (1/2 : ℝ) • (x+y) = (1/2 : ℝ) • (x-y) by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    · rw [show y - (1/2 : ℝ) • (x+y) = (1/2 : ℝ) • (y-x) by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2), norm_sub_rev]
      linarith

theorem reference_projection_criterion {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (T U : X →+ Y) (R : Z →+ X) (H K : Z →+ Y)
    (observations : ∀ z, T (R z) + H z = U (R z) + K z)
    (same : H = K) (rich : Function.Surjective R) : T = U := by
  subst K
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := rich x
  exact add_right_cancel (observations z)

end PhysicsLab.NestedHorizons
