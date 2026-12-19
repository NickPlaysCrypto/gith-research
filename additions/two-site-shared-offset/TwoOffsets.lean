import Std
set_option warningAsError true

theorem differential_shift (u v s h a b : Int) :
    (u*s+h+a) - (v*s+h+b) = (u-v)*s+(a-b) := by grind

theorem unequal_offset_alias (u v s h e : Int) :
    u*(s+e)+(h-u*e) = u*s+h ∧ v*(s+e)+(h-v*e) = v*s+h := by
  constructor <;> grind

theorem contrast_identifies (u v s t h k : Int) (different : u ≠ v)
    (first : u*s+h = u*t+k) (second : v*s+h = v*t+k) : s=t := by
  have p : (u-v)*(s-t) = 0 := by grind
  rw [Int.mul_eq_zero] at p
  omega
