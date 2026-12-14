import Mathlib

namespace SkyClosure

noncomputable def along (u x y : ℝ) := Real.sin u*x + Real.cos u*y

theorem cancellation (a b c x y : ℝ) :
    Real.sin (b-c) * along a x y + Real.sin (c-a) * along b x y +
    Real.sin (a-b) * along c x y = 0 := by
  simp only [along,Real.sin_sub]
  ring

theorem project (u x y x₀ y₀ r : ℝ) (hr : 0 ≤ r)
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

theorem budget (w y p f a b e r : ℝ) (data : |y-p*f-a| ≤ e)
    (move : |a-b| ≤ r) : |w*(y-p*f-b)| ≤ |w| * (e+r) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show y-p*f-b = y-p*f-a+(a-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add data move)

theorem parallax (z p q : ℝ) (hp : 0 ≤ p) (opposes : z*q ≤ 0) :
    |z| ≤ |z-p*q| := by
  have h := mul_nonpos_of_nonneg_of_nonpos hp opposes
  nlinarith only [sq_abs z,sq_abs (z-p*q), abs_nonneg z,abs_nonneg (z-p*q),h,sq_nonneg (p*q)]

set_option maxHeartbeats 1000000
theorem closure (a b c x y z f g h u v p ea eb ec da dc : ℝ)
    (ha : |x-p*f-along a u v| ≤ ea+da)
    (hb : |y-p*g-along b u v| ≤ eb)
    (hc : |z-p*h-along c u v| ≤ ec+dc)
    (hp : 0 ≤ p)
    (opp : (Real.sin (b-c)*x + Real.sin (c-a)*y + Real.sin (a-b)*z) *
      (Real.sin (b-c)*f + Real.sin (c-a)*g + Real.sin (a-b)*h) ≤ 0) :
    |Real.sin (b-c)*x + Real.sin (c-a)*y + Real.sin (a-b)*z| ≤
      |Real.sin (b-c)| * (ea+da) + |Real.sin (c-a)| * eb + |Real.sin (a-b)| * (ec+dc) := by
  apply (parallax _ _ _ hp opp).trans
  have aux (w t s : ℝ) (e : |t| ≤ s) : |w*t| ≤ |w| * s := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)
  have ma := aux (Real.sin (b-c)) _ _ ha
  have mb := aux (Real.sin (c-a)) _ _ hb
  have mc := aux (Real.sin (a-b)) _ _ hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ma,abs_le.mp mb,abs_le.mp mc,cancellation a b c u v]

theorem geometry (a b f g axis cosi : ℝ)
    (tr : a^2+b^2+f^2+g^2 = axis^2*(1+cosi^2))
    (det : a*g-b*f=axis^2*cosi) :
    (a+g)^2+(b-f)^2=axis^2*(1+cosi)^2 ∧
    (a-g)^2+(b+f)^2=axis^2*(1-cosi)^2 := by
  constructor <;> linarith

theorem face (a b f g : ℝ) (h : (a+g)^2+(b-f)^2=0 ∨ (a-g)^2+(b+f)^2=0)
    (x y : ℝ) : (a*x+f*y)^2+(b*x+g*y)^2=(a^2+b^2)*(x^2+y^2) := by
  rcases h with h|h
  · have h1 : a = -g := by nlinarith [sq_nonneg (b-f)]
    have h2 : b = f := by nlinarith [sq_nonneg (a+g)]
    rw [h1,h2]
    ring
  · have h1 : a = g := by nlinarith [sq_nonneg (b+f)]
    have h2 : b = -f := by nlinarith [sq_nonneg (a-g)]
    rw [h1,h2]
    ring

end SkyClosure
