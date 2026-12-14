import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

namespace Switch

-- P receives AB(l-x), BC(z). Q receives CA(h), BC(l-y).
-- The direct edge carries (a,b,c).
theorem row (l x y z h a b c : ℝ) :
    ((l-x)+a=l ∧ x+z+b=l ∧ (l-z)+c=l ∧
     (l-h)+a=l ∧ (l-y)+b=l ∧ h+y+c=l ∧ a+b+c=l) ↔
    (x+y+z=l ∧ h=x ∧ a=x ∧ b=y ∧ c=z) := by
  constructor
  · rintro ⟨s,t,u,v,w,d,e⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨s,t,u,v,w⟩
    repeat' apply And.intro
    all_goals linarith

theorem junction (l a b c : ℝ) :
    (a+(l-c)=l ∧ (l-a)+b=l ∧ (l-b)+c=l) ↔ (a=b ∧ b=c) := by
  constructor
  · rintro ⟨h,j,k⟩
    constructor <;> linarith
  · rintro ⟨h,j⟩
    repeat' apply And.intro
    all_goals linarith

theorem link (l x y z : ℝ) : (x+y=l ∧ y+z=l) ↔ y=l-x ∧ z=x := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem pair (l a t s b u : ℝ) :
    (a+t+s=l ∧ s+u+b=l) ↔ (s=l-a-t ∧ b=a+t-u) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def step (a : ℝ) (p : ℝ × ℝ) := a+p.1-p.2

theorem walk_real (L : List (ℝ × ℝ)) (a : ℝ) :
    L.foldl step a = a + (L.map (fun p => p.1-p.2)).sum := by
  induction L generalizing a with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    unfold step
    linarith

theorem close_real (L : List (ℝ × ℝ)) (a : ℝ) :
    L.foldl step a = a ↔ (L.map (fun p => p.1-p.2)).sum = 0 := by
  rw [walk_real]
  constructor <;> intro h <;> linarith

variable {G : Type} [Group G]

-- Groupoid equations in a common frame at the three color vertices.
theorem eliminate_CA (out prev b d c : G) :
    (out*b*c=1 ∧ prev*d*c=1) ↔
    (out=prev*(d*b⁻¹) ∧ c=(prev*d)⁻¹) := by
  constructor
  · rintro ⟨h,k⟩
    have e : out*b=prev*d := mul_right_cancel (h.trans k.symm)
    constructor
    · rw [← mul_assoc,← e]; group
    · calc
        c = (prev*d)⁻¹ * (prev*d*c) := by group
        _ = (prev*d)⁻¹ := by rw [k,mul_one]
  · rintro ⟨rfl,rfl⟩
    constructor <;> group

theorem walk_group (L : List G) (a : G) :
    L.foldl (· * ·) a = a * L.prod := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => rw [List.foldl_cons,ih,List.prod_cons,mul_assoc]

theorem close_group (L : List G) (a : G) :
    L.foldl (· * ·) a = a ↔ L.prod=1 := by
  rw [walk_group]
  constructor
  · intro h
    exact mul_left_cancel (h.trans (mul_one a).symm)
  · intro h;rw [h,mul_one]

theorem cyclic_step (a b : G) (h : a*b*a⁻¹=b*b) (f : a=1) : b=1 := by
  rw [f,one_mul,inv_one,mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one b).symm)

theorem split_case (a b c d t : G)
    (h₁ : a*b*a⁻¹=b*b) (h₂ : b*c*b⁻¹=c*c)
    (h₃ : c*d*c⁻¹=d*d) (h₄ : d*a*d⁻¹=a*a)
    (u : t⁻¹*a=1) (v : t*b⁻¹=1) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ t=1 := by
  have e : a=t := mul_left_cancel (u.trans (inv_mul_cancel t).symm)
  have f : t=b := mul_right_cancel (v.trans (mul_inv_cancel b).symm)
  rw [e,f] at h₁
  have h : b=b*b := by
    calc
      b = b*b*b⁻¹ := by group
      _ = b*b := h₁
  have hb : b=1 := mul_left_cancel (h.symm.trans (mul_one b).symm)
  have hc := cyclic_step _ _ h₂ hb
  have hd := cyclic_step _ _ h₃ hc
  exact ⟨cyclic_step _ _ h₄ hd,hb,hc,hd,f.trans hb⟩

theorem joined_case (a b t : G) :
    (t⁻¹*a)*(t*b⁻¹)=1 ↔ t⁻¹*a*t=b := by
  rw [← mul_assoc]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (mul_inv_cancel b).symm)
  · intro h
    rw [h,mul_inv_cancel]

end Switch
