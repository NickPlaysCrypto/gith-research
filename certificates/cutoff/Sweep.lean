import Bound
open Finset
namespace GroupCutoff.Strategy.Sweep

/-- b counts healthy items, d counts positives. D is the target number
of positives at which we want to force individual testing. -/
def Point (b D d : ℕ) : Prop :=
  ∀ h, h+1 < d+b → h+D+1 < 2*d+b → ¬ Fits d (d+b) h

/-- The entire upper tail in the column b. -/
def Wall (b D a : ℕ) : Prop := ∀ d, a ≤ d → Point b D d

theorem seed {b D d h : ℕ} (z : Profile.Bad d h (.one (d+b)))
    (enough : 2*d+b ≤ h+D+2) : Point b D d := by
  intro k _ hk f
  exact Profile.relax z (show k ≤ h by omega) (Profile.plain.mpr f)

theorem start (D : ℕ) : Wall 1 D 1 := by
  intro d _ h h₁ _ f
  have := one_negative f rfl
  omega

theorem weaken {b D E a : ℕ} (w : Wall b D a) (le : D ≤ E) : Wall b E a := by
  intro d ad h x y
  exact w d ad h x (by omega)

theorem up {b D d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (left : Point b D (d+1)) (down : Point (b+1) D d) : Point (b+1) D (d+1) := by
  intro h
  induction h with
  | zero =>
    intro _ _ f
    exact Nat.lt_irrefl 0 (depth_pos f (by omega) (by omega))
  | succ k ih =>
    intro x y f
    rcases branches f (by omega) (by omega) with g | ⟨g,_⟩ | ⟨pos,g⟩
    · exact ih (by omega) (by omega) g
    · rw [show d+1+(b+1)-1 = d+1+b by omega] at g
      exact left k (by omega) (by omega) g
    · rw [show d+1+(b+1)-1 = d+(b+1) by omega,Nat.add_sub_cancel] at g
      exact down (k-1) (by omega) (by omega) g

theorem beyond {b D d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (ge : D ≤ d) (down : Point b D d) : Point b D (d+1) := by
  intro h x _ f
  have := depth_pos f (by omega) (by omega)
  have k : Profile.Bad ((d+1)-1) (h-1) (.one (d+1+b-1)) := by
    rw [show d+1+b-1 = d+b by omega,Nat.add_sub_cancel]
    intro g
    exact down _ (by omega) (by omega) (Profile.plain.mp g)
  exact Profile.shift (d := d+1) (n := d+1+b) (h := h)
    (decide_eq_true (by omega)) k (Profile.plain.mpr f)

theorem advance {b D s a : ℕ} (hb : 0 < b) (hs : 0 < s)
    (w : Wall b D a) (step : a ≤ s+1 ∨ D ≤ s)
    (p : Point (b+1) D s) : Wall (b+1) D s := by
  intro d le
  induction d, le using Nat.le_induction with
  | base => exact p
  | succ d le ih =>
    by_cases h : D ≤ d
    · exact beyond (by omega) (by omega) h ih
    · exact up hb (by omega) (w _ (by omega)) ih

theorem carry {b D a : ℕ} (hb : 0 < b) (ha : 0 < a) (le : a ≤ D) (w : Wall b D a) :
    Wall (b+1) (D+1) a := by
  apply advance hb ha (weaken w (by omega : D ≤ D+1)) (by omega)
  intro h _ y f
  obtain ⟨n,U,s,e,k,ok⟩ := f
  obtain ⟨V,vu,c⟩ := exists_subset_card_eq (s := U) (n := a+b) (by omega)
  exact w a le_rfl h (by omega) (by omega) ⟨n,V,s,c,k,fun A av => ok A (av.trans vu)⟩

theorem close {b D a d : ℕ} (w : Wall b D a) (ad : a ≤ d) (ge : D ≤ d) :
    Exact d (d+b) := by
  apply optimal
  intro s ok
  by_contra! h
  exact w d ad _ (by omega) (by omega) ⟨d+b,univ,s,by simp,le_rfl,fun A _ c => ok A c⟩
end GroupCutoff.Strategy.Sweep

namespace GroupCutoff.Strategy.Sweep

def Covered (m : ℕ) : Prop := ∀ b, 0 < b → b ≤ m → ∀ d, 10*b ≤ 17*d → Exact d (d+b)

def Frame (b D x y : ℕ) : Prop := Wall b D x ∧ Wall b (D+1) y ∧ Covered b

theorem extend {b D x y : ℕ} (before : Covered b)
    (low : Wall (b+1) D x) (high : Wall (b+1) (D+1) y)
    (ok : x ≤ D ∧ 17*D < 10*(b+1)+17) : Frame (b+1) D x y := by
  refine ⟨low,high,?_⟩
  intro i pos le d ratio
  by_cases h : i ≤ b
  · exact before i pos h d ratio
  have : i = b+1 := by omega
  subst i
  exact close low (by omega) (by omega)

theorem initial : Frame 1 1 1 1 :=
  extend (b := 0) (by intro i hp h; omega) (start _) (start _) (by decide)
end GroupCutoff.Strategy.Sweep
