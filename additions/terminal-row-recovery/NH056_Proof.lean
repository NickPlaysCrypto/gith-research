import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace PhysicsLab.NestedHorizons

theorem exterior_equal_endpoints (a b c p q : ℝ) (hb : 0 < b)
    (hp : a * c = b * p) (hq : a * c = b * q) : p = q := by
  exact mul_left_cancel₀ hb.ne' (hp.symm.trans hq)

theorem exterior_coupling_split (x y z k : ℝ) :
    x - 6 * k * (x - z) - (y - 6 * k * (y - z)) =
      (1 - 6 * k) * (x - y) := by
  ring

theorem exterior_response_uniqueness {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B dB : ℝ → E) (d : ℝ → ℝ) (a b K L : ℝ)
    (hab : a ≤ b) (hk : 0 < K) (hl : 0 ≤ L)
    (hc : ContinuousOn B (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt B (dB x) (Ici x) x)
    (h0 : B a = 0)
    (obs : ∀ x ∈ Icc a b, 0 ≤ d x ∧ d x ≤ L * ‖B x‖)
    (evol : ∀ x ∈ Ico a b, ‖dB x‖ ≤ K * ‖B x‖ + d x) :
    ∀ x ∈ Icc a b, B x = 0 ∧ d x = 0 := by
  have start : ‖B a‖ ≤ 0 := by simp [h0]
  have bound : ∀ x ∈ Ico a b, ‖dB x‖ ≤ (K + L) * ‖B x‖ + 0 := by
    intro x hx
    have ho := (obs x ⟨hx.1, hx.2.le⟩).2
    linarith [evol x hx]
  have positive : K + L ≠ 0 := by linarith
  intro x hx
  have est := norm_le_gronwallBound_of_norm_deriv_right_le hc hd start bound x hx
  rw [gronwallBound_of_K_ne_0 positive] at est
  have bz : B x = 0 := by simpa using est
  have ds := (obs x hx).2
  rw [bz, norm_zero, mul_zero] at ds
  exact ⟨bz, le_antisymm ds (obs x hx).1⟩

theorem exterior_diamond_row (a b : ℕ → ℝ) (A B : ℕ → ℕ → ℝ)
    (n : ℕ) (nz : ∀ j < n, a j ≠ 0)
    (zeroA : ∀ j k, j < k → A j k = 0)
    (zeroB : ∀ j k, j < k → B j k = 0)
    (stepA : ∀ j < n, ∀ k, A (j+1) k =
      a j * (A j k + (if j+1 = k then 1 else 0)) - (if j = k then 1 else 0))
    (stepB : ∀ j < n, ∀ k, B (j+1) k =
      b j * (B j k + (if j+1 = k then 1 else 0)) - (if j = k then 1 else 0))
    (obs : ∀ k, 0 < k → A n k = B n k) : ∀ j < n, a j = b j := by
  induction n with
  | zero => intro j hj; exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have last := obs (n+1) (Nat.succ_pos n)
    rw [stepA n hn, stepB n hn, zeroA n (n+1) hn, zeroB n (n+1) hn] at last
    have same : a n = b n := by simpa using last
    have old : ∀ k, 0 < k → A n k = B n k := by
      intro k hk
      have e := obs k hk
      rw [stepA n hn, stepB n hn, ← same] at e
      apply mul_left_cancel₀ (nz n hn)
      linarith
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · exact ih (fun i hi => nz i (Nat.lt_succ_of_lt hi))
        (fun i hi => stepA i (Nat.lt_succ_of_lt hi))
        (fun i hi => stepB i (Nat.lt_succ_of_lt hi)) old j lt
    · rw [eq, same]

end PhysicsLab.NestedHorizons
