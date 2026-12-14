import Axis

/-! The semialgebraic-graph step of the necessity argument.
A finite sign description of a single-valued real graph gives a nonzero
annihilating polynomial. The production of that description is external. -/
noncomputable section
namespace CountGraph
open Finset Filter Topology MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype J]

def point (x : I → ℝ) (y : ℝ) : Option I → ℝ := fun i => i.elim y x
def polarity (t : ℝ) := (decide (t < 0), decide (0 < t))

theorem signStable (f : ℝ → ℝ) (y : ℝ) (h : Continuous f) (hne : f y ≠ 0) :
    ∀ᶠ t in 𝓝[>] y, polarity (f t) = polarity (f y) := by
  have hf : Tendsto f (𝓝[>] y) (𝓝 (f y)) := h.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hl|hg
  · filter_upwards [hf.eventually_lt_const hl] with t ht
    simp [polarity,hl,ht,not_lt_of_ge hl.le,not_lt_of_ge ht.le]
  · filter_upwards [hf.eventually_const_lt hg] with t ht
    simp [polarity,hg,ht,not_lt_of_ge hg.le,not_lt_of_ge ht.le]

theorem relation (D : Set (I → ℝ)) (g : (I → ℝ) → ℝ)
    (P : J → MvPolynomial (Option I) ℝ) (B : (J → Bool × Bool) → Prop)
    (h : ∀ x ∈ D, ∀ y, B (fun j => polarity (eval (point x y) (P j))) ↔ y = g x) :
    ∃ Q : MvPolynomial (Option I) ℝ, Q ≠ 0 ∧ ∀ x ∈ D, eval (point x (g x)) Q = 0 := by
  let S := univ.filter (fun j => P j ≠ 0)
  refine ⟨∏ j ∈ S, P j,prod_ne_zero_iff.mpr (fun i hi => (mem_filter.mp hi).2),?_⟩
  intro x hx
  rw [map_prod]
  by_contra hn
  have same : ∀ᶠ y in 𝓝[>] (g x), ∀ i, polarity (eval (point x y) (P i)) =
      polarity (eval (point x (g x)) (P i)) := by
    rw [eventually_all]
    intro i
    by_cases he : P i = 0
    · simp [he]
    have cp : Continuous (point x) := continuous_pi fun j => by
      cases j
      · exact continuous_id
      · exact continuous_const
    exact signStable (fun y => eval (point x y) (P i)) (g x) ((P i).continuous_eval.comp cp)
      (prod_ne_zero_iff.mp hn i (mem_filter.mpr ⟨mem_univ i,he⟩))
  obtain ⟨t,ht,hs⟩ := (same.and (show ∀ᶠ y in 𝓝[>] (g x), g x < y from
    self_mem_nhdsWithin)).exists
  have b := (h x hx (g x)).2 rfl
  rw [← funext ht] at b
  exact hs.ne' ((h x hx t).1 b)

end CountGraph
