import GroupRank

/-! Exact equivalences for the scalar equations, with denominators checked.
The logistic equation is its stationarity condition. The magnetic equation
is a fixed point, without any assertion of thermodynamic stability. -/

noncomputable section

namespace ScalarLaws

open Real Finset GroupRank

variable {d : ℕ}

def sigmoid (z : ℝ) := exp z / (exp z + 1)

theorem tanh_double (x : ℝ) :
    tanh x = (exp (2*x) - 1) / (exp (2*x) + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, two_mul, exp_add, exp_neg]
  have he := exp_pos x
  field_simp

theorem sigmoid_shift (x a : ℝ) :
    sigmoid (x-a) = 1 - exp a / (exp x + exp a) := by
  unfold sigmoid
  rw [exp_sub]
  have hx := exp_pos x
  have ha := exp_pos a
  field_simp
  ring

theorem tanh_sigmoid (z : ℝ) : tanh z = 2 * sigmoid (2*z) - 1 := by
  rw [tanh_double, sigmoid]
  have h := exp_pos (2*z)
  field_simp
  ring

/-- Conversion from the real weighted logistic stationarity condition
to the signed mean-field magnet. -/
theorem logistic_iff_magnet (p a : Fin d → ℝ) (hp : ∑ i, p i = 1)
    (b m l : ℝ) (hl : l ≠ 0) :
    let x := b - l * (1+m)/2
    x = b - l * ∑ i, p i * sigmoid (x - a i) ↔
    m = ∑ i, p i * tanh ((-l/4)*m + ((b - a i)/2 - l/4)) := by
  intro x
  have he : (∑ i, p i * tanh ((-l/4)*m + ((b - a i)/2 - l/4))) =
      2 * (∑ i, p i * sigmoid (x-a i)) - 1 := by
    calc
      _ = ∑ i, (2 * (p i * sigmoid (x-a i)) - p i) := by
        apply sum_congr rfl
        intro i _
        rw [tanh_sigmoid, show 2 * ((-l/4)*m + ((b - a i)/2 - l/4)) = x - a i by
          dsimp [x]; ring]
        ring
      _ = _ := by rw [sum_sub_distrib, ← Finset.mul_sum, hp]
  rw [he]
  constructor
  · intro h
    apply mul_left_cancel₀ hl
    dsimp [x] at h ⊢
    linear_combination -2 * h
  · intro h
    dsimp [x] at h ⊢
    linear_combination -l/2 * h

/-- Z = x - b + λ, r_i = exp(a_i - b + λ), b_i = -λ p_i. -/
theorem logistic_iff_polynomial (p a : Fin d → ℝ) (hp : ∑ i, p i = 1)
    (x b l : ℝ) :
    let z := x - b + l
    let r := fun i => exp (a i - b + l)
    x = b - l * ∑ i, p i * sigmoid (x - a i) ↔
      z * (den r).eval (exp z) + (num r (fun i => -l * p i)).eval (exp z) = 0 := by
  intro z r
  rw [← clear_groups r _ _ _ (fun i => add_pos (exp_pos _) (exp_pos _) |>.ne')]
  have he : (∑ i, -l * p i * r i / (exp z + r i)) =
      l * (∑ i, p i * sigmoid (x - a i)) - l := by
    calc
      _ = ∑ i, (l * (p i * sigmoid (x - a i)) - l * p i) := by
        apply sum_congr rfl
        intro i _
        rw [show x - a i = z - (a i - b + l) by dsimp [z]; ring, sigmoid_shift]
        dsimp [r]
        ring
      _ = _ := by rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_one]
  rw [he]
  dsimp [z]
  constructor <;> intro h <;> linarith only [h]

/-- Frumkin adsorption in the convention K = θ/(1-θ) exp(-2aθ). -/
theorem frumkin_iff_magnet {θ k : ℝ} (ht : θ < 1) (hk : 0 < k) (a : ℝ) :
    k = θ / (1-θ) * exp (-2*a*θ) ↔
    2*θ-1 = tanh ((a/2)*(2*θ-1) + (a + log k)/2) := by
  rw [tanh_double, show 2*((a/2)*(2*θ-1) + (a + log k)/2) = 2*a*θ + log k by ring,
    exp_add, exp_log hk, show -2*a*θ = -(2*a*θ) by ring, exp_neg]
  have ho := sub_pos.mpr ht
  have he := exp_pos (2*a*θ)
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- The inverse Langevin equation, with the zero excluded. -/
theorem langevin_iff {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (exp (2*x) + 1) / (exp (2*x) - 1) - 1/x = t ↔
    ((t-1)*(2*x)+2) * exp (2*x) = (1+t)*(2*x)+2 := by
  have he : 0 < exp (2*x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- The finite-depth wave equation in dimensionless variables. -/
theorem waves_iff (y c u : ℝ) :
    u = (y+c*y^3)*tanh (y/2) ↔
    (y+c*y^3-u)*exp y = y+c*y^3+u := by
  rw [tanh_double, mul_div_cancel₀ y (by norm_num : (2 : ℝ) ≠ 0)]
  have h := exp_pos y
  field_simp
  constructor <;> intro he <;> linarith only [he]

end ScalarLaws
