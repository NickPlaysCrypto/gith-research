import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Clause
-- Each variable below names the A part of an AB or AC edge, or the B part
-- of a BC edge. The free ABC edge cv carries a full triple p,q,r.
def Checks (l x y z au bv cu du dv p q r : ℝ) : Prop :=
  x + au = l ∧ y + bv = l ∧
  z + cu + p = l ∧ (l-z) + q = l ∧ (l-cu) + r = l ∧
  du + dv = l ∧
  au + cu = l ∧ (l-au) + du = l ∧ (l-cu) + (l-du) = l ∧
  bv + p = l ∧ (l-bv) + q + dv = l ∧ r + (l-dv) = l ∧
  p + q + r = l

theorem exact_clause (l x y z au bv cu du dv p q r : ℝ) :
    Checks l x y z au bv cu du dv p q r ↔
    x+y+z=l ∧ au=l-x ∧ bv=l-y ∧ cu=x ∧ du=l-x ∧ dv=x ∧ p=y ∧ q=z ∧ r=x := by
  unfold Checks
  constructor <;> intro h <;> rcases h with ⟨a,b,c,d,e,f,g,h,i⟩
  · rcases i with ⟨i,j,k,t,u⟩
    repeat' apply And.intro
    all_goals linarith
  · repeat' apply And.intro
    all_goals linarith

theorem nonnegative (l x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+y+z=l) : 0 ≤ l-x ∧ 0 ≤ l-y ∧ 0 ≤ l-z := by
  constructor
  · linarith
  constructor <;> linarith

theorem path (l a b c : ℝ) :
    (a+b=l ∧ b+c=l) ↔ (b=l-a ∧ c=a) := by
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

theorem copy (l a b c : ℝ) :
    (a+(l-c)=l ∧ (l-a)+b=l ∧ (l-b)+c=l) ↔ (a=b ∧ b=c) := by
  constructor
  · rintro ⟨h,j,k⟩
    constructor <;> linarith
  · rintro ⟨h,j⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem all_zeros (l a : ℝ) (h : a+a+(l-a)=l) : a=0 := by linarith

theorem and_gate (x y z a b c : ℕ) (hx : x ≤ 1) (_hy : y ≤ 1)
    (p : z+a=x) (q : z+b=y) (r : a+y=c) (hc : c ≤ 1) :
    (z=1 ↔ x=1 ∧ y=1) ∧ a=x-z ∧ b=y-z ∧ c=x-z+y := by omega
end Clause
