import Std
set_option warningAsError true

def phaseOdd (a b c d : Int) : Int := 2*(a-c)*(d-b)*(a-b+c-d)

theorem phase_shift (a b c d : Int) :
    phaseOdd b c d a = phaseOdd a b c d := by unfold phaseOdd; grind

theorem phase_reversal (a b c d : Int) :
    phaseOdd a d c b = -phaseOdd a b c d := by unfold phaseOdd; grind

theorem reflection_obstruction (a b c d : Int)
    (h : phaseOdd a b c d ≠ 0) :
    ¬(b=d ∨ (a=b ∧ c=d) ∨ a=c ∨ (a=d ∧ b=c)) := by
  unfold phaseOdd at h
  grind

theorem matched_powers :
    (16+6+6+6 : Int) = 14+2+8+10 ∧
    (16-6 : Int)^2+(6-6 : Int)^2 = (14-8)^2+(10-2)^2 ∧
    (16-6+6-6 : Int)^2 = (14-2+8-10)^2 ∧
    phaseOdd 16 6 6 6 = 0 ∧ phaseOdd 14 2 8 10 = 960 ∧
    phaseOdd 14 10 8 2 = -960 := by decide

theorem zero_does_not_imply_reflection :
    phaseOdd 4 3 0 1 = 0 ∧
    ¬((3 : Int)=1 ∨ ((4 : Int)=3 ∧ (0 : Int)=1) ∨ (4 : Int)=0 ∨
       ((4 : Int)=1 ∧ (3 : Int)=0)) := by decide
