import Mathlib

namespace ScanClosure

noncomputable def along (u x y : ℝ) := Real.sin u*x + Real.cos u*y

theorem cancellation (a b c x y : ℝ) :
    Real.sin (b-c) * along a x y + Real.sin (c-a) * along b x y +
    Real.sin (a-b) * along c x y = 0 := by
  simp only [along,Real.sin_sub]
  ring

theorem projected (u x y x₀ y₀ r : ℝ) (hr : 0 ≤ r)
    (h : (x-x₀)^2 + (y-y₀)^2 ≤ r^2) :
    |along u x y - along u x₀ y₀| ≤ r := by
  have e : (along u x y - along u x₀ y₀)^2 +
      (Real.cos u*(x-x₀) - Real.sin u*(y-y₀))^2 = (x-x₀)^2 + (y-y₀)^2 := by
    unfold along
    calc
      _ = ((Real.sin u)^2 + (Real.cos u)^2)*((x-x₀)^2 + (y-y₀)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]
  rw [abs_le]
  constructor <;> nlinarith only [h, hr, e, sq_nonneg (Real.cos u*(x-x₀) - Real.sin u*(y-y₀))]

theorem negative_product {w z a b : ℝ} (ha : w ≤ a) (hb : z ≤ b)
    (na : a ≤ 0) (nb : b ≤ 0) : a*b ≤ w*z := by
  exact (mul_le_mul_of_nonpos_right ha nb).trans (mul_le_mul_of_nonpos_left hb (ha.trans na))

set_option maxHeartbeats 2400000
theorem no_slow_path (a b c p x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (pa : 0 ≤ p)
    (wa : Real.sin (b-c) ≤ -0.001884460784)
    (wb : Real.sin (c-a) ∈ Set.Icc (0:ℝ) 0.002680452091)
    (wc : Real.sin (a-b) ≤ -0.000795993315)
    (ha : |along a x₁ y₁ + p*0.4661727548 + 6.19715961| ≤ 0.24485058)
    (hb : |along b x₂ y₂ + p*0.4661641121 + 5.53627083| ≤ 0.27266817)
    (hc : |along c x₃ y₃ + p*0.4661514759 + 6.1161286| ≤ 0.24221358)
    (va : (x₁-x₂)^2 + (y₁-y₂)^2 ≤ (1.15*0.07407218)^2)
    (vc : (x₃-x₂)^2 + (y₃-y₂)^2 ≤ (1.15*0.17611972)^2) : False := by
  have hx := projected a x₁ y₁ x₂ y₂ _ (by norm_num) va
  have hz := projected c x₃ y₃ x₂ y₂ _ (by norm_num) vc
  have a1 : along a x₂ y₂ ≤ -5.8671260230-p*0.4661727548 := by
    linarith only [(abs_le.mp hx).1,(abs_le.mp ha).2]
  have b1 : -5.808939-p*0.4661641121 ≤ along b x₂ y₂ := by
    linarith only [(abs_le.mp hb).1]
  have c1 : along c x₂ y₂ ≤ -5.6713773420-p*0.4661514759 := by
    linarith only [(abs_le.mp hz).1,(abs_le.mp hc).2]
  have q1 := negative_product wa a1 (by norm_num) (by linarith only [pa])
  have q3 := negative_product wc c1 (by norm_num) (by linarith only [pa])
  have q2 := (mul_le_mul_of_nonpos_right wb.2 (show -5.808939-p*0.4661641121 ≤ 0 by
    linarith only [pa])).trans (mul_le_mul_of_nonneg_left b1 wb.1)
  linarith only [q1,q2,q3,cancellation a b c x₂ y₂,pa]

end ScanClosure
