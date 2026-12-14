import Mathlib

/-! A conditional consequence of the log-radical bound at η = 1/16.
The threshold B is a parameter. This file does not import an abc proof. -/

namespace QuarticThreshold
open UniqueFactorizationMonoid

theorem radical_estimate {x y c z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hz : 0 < z) (eqn : x^4+y^4=c*z^4) :
    4*c*radical (x^4*y^4*(c*z^4))^4 ≤ (c*z^4)^3*radical c^4 := by
  have hr := Nat.radical_pos c
  have hr₁ : x^4*y^4 ≠ 0 := by positivity
  have hr₂ : c*z^4 ≠ 0 := by positivity
  have hr₃ : x*y ≠ 0 := by positivity
  have hr₄ : radical c*z ≠ 0 := by positivity
  have h : radical (x^4*y^4*(c*z^4)) ≤ x*y*(radical c*z) := by
    apply Nat.le_of_dvd (by positivity)
    apply (Nat.radical_dvd_iff (by positivity)).2
    rw [Nat.primeFactors_mul hr₁ hr₂, Nat.primeFactors_mul hr₃ hr₄,
      Nat.primeFactors_mul (pow_ne_zero 4 hx.ne') (pow_ne_zero 4 hy.ne'),
      Nat.primeFactors_mul hc.ne' (pow_ne_zero 4 hz.ne'), Nat.primeFactors_mul hx.ne' hy.ne',
      Nat.primeFactors_mul hr.ne' hz.ne',
      Nat.primeFactors_radical]
    simp [Nat.primeFactors_pow]
  have hxy : 2*(x*y)^2 ≤ c*z^4 := by
    rw [← eqn]
    nlinarith [sq_nonneg ((x:ℤ)^2-y^2)]
  calc
    _ ≤ 4*c*(x*y*(radical c*z))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)
    _ = (2*(x*y)^2)^2 * (c*z^4*radical c^4) := by ring
    _ ≤ (c*z^4)^2 * (c*z^4*radical c^4) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxy 2)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem above_threshold (B : ℝ)
    (abc : ∀ a b t : ℕ, 0 < a → 0 < b → a+b=t → a.Coprime b →
      B ≤ Real.log t → (1 - 1/16 : ℝ) * Real.log t < Real.log (radical (a*b*t) : ℕ))
    {x y c z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hz : 0 < z)
    (cop : x.Coprime y) (eqn : x^4+y^4=c*z^4) :
    Real.log (c*z^4 : ℕ) < B ∨ 4*c*(max (max x y) z)^3 < radical c^4 := by
  by_cases below : Real.log (c*z^4 : ℕ) < B
  · exact Or.inl below
  right
  let t := c*z^4
  let R := radical (x^4*y^4*t)
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < R := Nat.radical_pos _
  have hab : (1 - 1/16 : ℝ) * Real.log t < Real.log R :=
    abc _ _ _ (pow_pos hx 4) (pow_pos hy 4) eqn ((cop.pow_left 4).pow_right 4) (le_of_not_gt below)
  have hpow : t^15 < R^16 := by
    have h : (t:ℝ)^15 < (R:ℝ)^16 := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      norm_num
      linarith
    exact_mod_cast h
  have hmax : (max (max x y) z)^4 ≤ t := by
    have hx₄ : x^4 ≤ t := (Nat.le_add_right _ _).trans_eq eqn
    have hy₄ : y^4 ≤ t := (Nat.le_add_left _ _).trans_eq eqn
    have hz₄ : z^4 ≤ t := Nat.le_mul_of_pos_left _ hc
    rcases le_total (max x y) z with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    rcases le_total x y with hxy|hyx
    · rwa [max_eq_right hxy]
    · rwa [max_eq_left hyx]
  have bound : (4*c)^4*t^3 < (radical c^4)^4 := by
    have chain : (4*c)^4*t^3*t^12 < (radical c^4)^4*t^12 := by
      calc
        _ = (4*c)^4*t^15 := by ring
        _ < (4*c)^4*R^16 := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
        _ = (4*c*R^4)^4 := by ring
        _ ≤ (t^3*radical c^4)^4 := Nat.pow_le_pow_left (radical_estimate hx hy hc hz eqn) 4
        _ = _ := by ring
    exact lt_of_not_ge (fun h => chain.not_ge (Nat.mul_le_mul_right _ h))
  have hfinal : (4*c*(max (max x y) z)^3)^4 < (radical c^4)^4 := by
    calc
      _ = (4*c)^4*((max (max x y) z)^4)^3 := by ring
      _ ≤ (4*c)^4*t^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax 3)
      _ < _ := bound
  exact lt_of_not_ge (fun h => hfinal.not_ge (Nat.pow_le_pow_left h 4))

end QuarticThreshold
