import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Amplification
open Finset
variable {m : ℕ}
abbrev Table (m : ℕ) := Fin m → Fin m → Fin m → ℤ

def Lines (x : Table m) (l : ℤ) : Prop :=
  (∀ i j, ∑ k, x i j k = l) ∧
  (∀ i k, ∑ j, x i j k = l) ∧
  (∀ j k, ∑ i, x i j k = l)

def fill (x : Table m) (a b c : Fin m) (t : ℤ) : Table m :=
  fun i j k => x i j k + if i = a ∧ j = b ∧ k = c then t else 0

-- External values at the three exposed lines must agree.
theorem balance (x : Table m) (a b c : Fin m) (u v w l : ℤ)
    (h₁ : ∀ i j, (∑ k, x i j k) + (if i = a ∧ j = b then u else 0) = l)
    (h₂ : ∀ i k, (∑ j, x i j k) + (if i = a ∧ k = c then v else 0) = l)
    (h₃ : ∀ j k, (∑ i, x i j k) + (if j = b ∧ k = c then w else 0) = l) :
    u = v ∧ u = w := by
  have r₁ := sum_congr (s₁ := univ) rfl (fun j _ => h₁ a j)
  have r₂ := sum_congr (s₁ := univ) rfl (fun k _ => h₂ a k)
  have s₁ := sum_congr (s₁ := univ) rfl (fun i _ => h₁ i b)
  have s₂ := sum_congr (s₁ := univ) rfl (fun k _ => h₃ b k)
  simp [sum_add_distrib] at r₁ r₂ s₁ s₂
  rw [sum_comm] at r₂ s₂
  exact ⟨by linarith, by linarith⟩

theorem restored (x : Table m) (a b c : Fin m) (u v w l : ℤ)
    (h₁ : ∀ i j, (∑ k, x i j k) + (if i = a ∧ j = b then u else 0) = l)
    (h₂ : ∀ i k, (∑ j, x i j k) + (if i = a ∧ k = c then v else 0) = l)
    (h₃ : ∀ j k, (∑ i, x i j k) + (if j = b ∧ k = c then w else 0) = l) :
    Lines (fill x a b c u) l := by
  obtain ⟨rfl,rfl⟩ := balance x a b c u v w l h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simpa [fill, sum_add_distrib, hi, hj] using h₁ i j
  · intro i k
    by_cases hi : i = a <;> by_cases hk : k = c <;>
      simpa [fill, sum_add_distrib, hi, hk] using h₂ i k
  · intro j k
    by_cases hj : j = b <;> by_cases hk : k = c <;>
      simpa [fill, sum_add_distrib, hj, hk] using h₃ j k

def cost (x : Table m) : ℤ := ∑ i, ∑ j, ∑ k, max 0 (-x i j k)

theorem cost_fill (x : Table m) (a b c : Fin m) (u : ℤ) (h : x a b c = 0) :
    cost (fill x a b c u) = cost x + max 0 (-u) := by
  have step (i j k : Fin m) :
      max 0 (-fill x a b c u i j k) = max 0 (-x i j k) +
        (if i = a then if j = b then if k = c then max 0 (-u) else 0 else 0 else 0) := by
    by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = c <;>
      simp [fill, hi, hj, hk, h]
  simp [cost, step, sum_add_distrib]

theorem amplified {B : Type} [Fintype B] (x : B → Table m) (a b c : Fin m)
    (u v w : B → ℤ) (l g : ℤ)
    (hz : ∀ s, x s a b c = 0)
    (h₁ : ∀ s i j, (∑ k, x s i j k) + (if i = a ∧ j = b then u s else 0) = l)
    (h₂ : ∀ s i k, (∑ j, x s i j k) + (if i = a ∧ k = c then v s else 0) = l)
    (h₃ : ∀ s j k, (∑ i, x s i j k) + (if j = b ∧ k = c then w s else 0) = l)
    (lower : ∀ s, Lines (fill (x s) a b c (u s)) l → g ≤ cost (fill (x s) a b c (u s))) :
    Fintype.card B * g ≤ ∑ s, (cost (x s) + max 0 (-u s)) := by
  have H (s : B) : g ≤ cost (x s) + max 0 (-u s) := by
    rw [← cost_fill _ _ _ _ _ (hz s)]
    exact lower s (restored _ _ _ _ _ _ _ _ (h₁ s) (h₂ s) (h₃ s))
  simpa using sum_le_sum (s := (univ : Finset B)) (fun i _ => H i)
end Amplification
