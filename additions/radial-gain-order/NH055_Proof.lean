import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem radial_separation_orientation (s r t : ℝ) (ht : 0 < t)
    (htr : t < r) (hrs : r < s) :
    s / r - 1 < s / t - 1 ∧ t^2 < r^2 := by
  have hr : 0 < r := lt_trans ht htr
  have hs : 0 < s := lt_trans hr hrs
  exact ⟨by linarith [div_lt_div_of_pos_left hs ht htr], by nlinarith⟩

theorem nodal_transport {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (R C : ℝ → ℝ) (hr : ∀ x ∈ I, DifferentiableAt ℝ R x)
    (hc : ∀ x ∈ I, DifferentiableAt ℝ C x)
    (law : ∀ x ∈ I, deriv R x * C x + R x * deriv C x = 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    R a * C a = R b * C b := by
  have zero : ∀ x ∈ I, HasDerivAt (fun z => R z * C z) 0 x := by
    intro x hx
    have h := (hr x hx).hasDerivAt.mul (hc x hx).hasDerivAt
    rw [law x hx] at h
    exact h
  exact op.is_const_of_deriv_eq_zero conn (f := fun z => R z * C z)
    (fun x hx => (zero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (zero x hx).deriv) ha hb

theorem nodal_expansion_readout (r c dr dc : ℝ) (hr : 0 < r) (hc : c ≠ 0)
    (law : dr * c + r * dc = 0) : 2 * dr / r = -(2 * dc) / c := by
  apply (div_eq_div_iff hr.ne' hc).2
  linarith

theorem sharp_gain_window (b d e : ℝ) (hd : 0 < d) (hb : d < b) (he : 0 ≤ e) :
    (∀ x y : ℝ, |x| ≤ e → |y| ≤ e →
      (1 + x) / (b + d) < (1 + y) / (b - d)) ↔ e * b < d := by
  have hp : 0 < b + d := by linarith
  have hm : 0 < b - d := by linarith
  constructor
  · intro h
    have w := (div_lt_div_iff₀ hp hm).mp (h e (-e) (by simp [abs_of_nonneg he])
      (by simp [abs_of_nonneg he]))
    linarith
  · intro h x y hx hy
    apply (div_lt_div_iff₀ hp hm).2
    have left := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hm.le
    have right := mul_le_mul_of_nonneg_right (abs_le.mp hy).1 hp.le
    linarith

end PhysicsLab.NestedHorizons
