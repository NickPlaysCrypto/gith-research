import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocating a prescribed energy and a signed moment

The input consists of two real weights on opposite sides of zero.
No geometry, spectrum, mode existence or observation model is assumed.
-/
namespace SignedWeights

theorem cone (r s E H : ℝ) (hr : r < 0) (hs : 0 < s) :
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = E ∧ x / r + y / s = H) ↔
      max (r * H) (s * H) ≤ E := by
  have hd : 0 < s - r := sub_pos.mpr (hr.trans hs)
  have rn := hr.ne
  have sn := hs.ne'
  constructor
  · rintro ⟨x,y,hx,hy,rfl,rfl⟩
    apply max_le
    · have hi : r * (x / r + y / s) = x + r * (y / s) := by
        field_simp <;> ring
      rw [hi]
      linarith [mul_nonpos_of_nonpos_of_nonneg hr.le (div_nonneg hy hs.le)]
    · have hi : s * (x / r + y / s) = s * (x / r) + y := by
        field_simp <;> ring
      rw [hi]
      linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (div_nonpos_of_nonneg_of_nonpos hx hr.le)]
  · intro h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    refine ⟨(-r)*(E-s*H)/(s-r), s*(E-r*H)/(s-r), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (neg_nonneg.mpr hr.le) (sub_nonneg.mpr h₂)) hd.le
    · exact div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr h₁)) hd.le
    · field_simp
      <;> ring
    · field_simp
      <;> ring

theorem sharp_example :
    (1 : ℝ) + 18 = 19 ∧ (1 : ℝ) / (-2) + 18 / 12 = 1 := by
  constructor <;> norm_num

end SignedWeights

