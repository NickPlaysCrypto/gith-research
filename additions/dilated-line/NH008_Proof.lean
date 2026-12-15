import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicsLab.NestedHorizons

theorem one_side (x y k l a b s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hoff : k * y - l * x ≠ 0) :
    0 < (k * (a * (y + s*l)) - l * (a * (x + s*k))) *
        (k * (b * (y + t*l)) - l * (b * (x + t*k))) := by
  have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hoff)
  linarith only [hpos]

theorem radial_balance (u : ℝ → ℝ) (R d w : ℝ) (hu : HasDerivAt u d R) :
    deriv (fun r => u r * u r + r * r * (w*w)) R = 0 ↔
      u R * d + R * (w*w) = 0 := by
  have h := (hu.mul hu).add (((hasDerivAt_id' R).mul (hasDerivAt_id' R)).mul_const (w*w))
  rw [show deriv (fun r => u r * u r + r * r * (w*w)) R = _ from h.deriv]
  constructor <;> intro he <;> linarith

theorem no_stationary_circle (u : ℝ → ℝ) (R d w : ℝ) (hu : HasDerivAt u d R)
    (hR : 0 < R) (h : 0 ≤ u R * d) (hw : w ≠ 0) :
    deriv (fun r => u r * u r + r * r * (w*w)) R ≠ 0 := by
  intro he
  have ht := (radial_balance u R d w hu).mp he
  exact (add_pos_of_nonneg_of_pos h (mul_pos hR (mul_self_pos.mpr hw))).ne' ht

theorem inverse_radius_profile (M H R w : ℝ) (hR : 0 < R) :
    deriv (fun r => 2*M/r + r*r*(H*H) + r*r*(w*w)) R = 0 ↔
      R^3 * (w^2 + H^2) = M := by
  have hr := hasDerivAt_id' R
  have hd := (((hasDerivAt_const R (2*M)).div hr hR.ne').add
    ((hr.mul hr).mul_const (H*H))).add ((hr.mul hr).mul_const (w*w))
  rw [show deriv (fun r => 2*M/r + r*r*(H*H) + r*r*(w*w)) R = _ from hd.deriv]
  field_simp
  constructor <;> intro he <;> linarith

end PhysicsLab.NestedHorizons
