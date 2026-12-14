import Mathlib

/- A sufficient condition for three observations from the same instrument
to separate two candidate predictions. Each model has its own free offset.
The first template may also be rescaled freely. The second supplies its
scaled velocities r,s,t. For a family, check the margin for every member. -/
namespace ObservationDesign

theorem separate (x y z u v w r s t a g h ex ey ez fx fy fz : ℝ)
    (hx : |x-g-a*u| ≤ ex) (hy : |y-g-a*v| ≤ ey) (hz : |z-g-a*w| ≤ ez)
    (kx : |x-h-r| ≤ fx) (ky : |y-h-s| ≤ fy) (kz : |z-h-t| ≤ fz)
    (gap : |v-w| * (ex+fx) + |w-u| * (ey+fy) + |u-v| * (ez+fz) <
      |(v-w)*r + (w-u)*s + (u-v)*t|) : False := by
  have bx := (abs_sub _ _).trans (add_le_add hx kx)
  have by' := (abs_sub _ _).trans (add_le_add hy ky)
  have bz := (abs_sub _ _).trans (add_le_add hz kz)
  apply (not_le_of_gt gap)
  rw [show (v-w)*r + (w-u)*s + (u-v)*t =
    (v-w)*((x-g-a*u)-(x-h-r)) + (w-u)*((y-g-a*v)-(y-h-s)) +
    (u-v)*((z-g-a*w)-(z-h-t)) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left bx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left by' (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left bz (abs_nonneg _))

/-- At identical nominal predictions, a difference larger than the two
error budgets rules out that model whatever the amplitude or offset. -/
theorem repeat_phase (x y g a u ex ey : ℝ)
    (hx : |x-g-a*u| ≤ ex) (hy : |y-g-a*u| ≤ ey) : |x-y| ≤ ex+ey := by
  rw [show x-y = (x-g-a*u)-(y-g-a*u) by ring]
  exact (abs_sub _ _).trans (add_le_add hx hy)

end ObservationDesign
