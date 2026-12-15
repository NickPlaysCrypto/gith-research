import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

namespace PhysicsLab.NestedHorizons

theorem three_degrees (d a b : ℤ) (hd : d = 1 ∨ d = -1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : d ≠ a+b := by
  omega

theorem interior_lower_bound {X : Type} [TopologicalSpace X]
    (D I : Set X) (p : X) (w r L : X → ℝ) (C : ℝ)
    (nearby : X → ℕ → Fin 6 → X) (scale : ℕ → ℝ)
    (compact : IsCompact D) (hp : p ∈ D) (hip : p ∈ I)
    (continuous : ContinuousOn (w-r) D)
    (base : w p = r p) (edge : ∀ x ∈ D, x ∉ I → r x ≤ w x)
    (pos : ∀ n, 0 < scale n)
    (inside : ∀ x ∈ D, x ∈ I → ∀ᶠ n in atTop, ∀ j, nearby x n j ∈ D)
    (quadratic : ∀ x ∈ D, x ∈ I → ∀ n,
      (∑ j, r (nearby x n j)) - 6*r x = C * scale n)
    (limit : ∀ x ∈ D, x ∈ I → Tendsto
      (fun n => ((∑ j, w (nearby x n j)) - 6*w x) / scale n) atTop (𝓝 (L x))) :
    ∃ x ∈ D, x ∈ I ∧ C ≤ L x := by
  obtain ⟨z,hz,low⟩ := compact.exists_isMinOn ⟨p,hp⟩ continuous
  have witness : ∃ x ∈ D, x ∈ I ∧ ∀ y ∈ D, w x - r x ≤ w y - r y := by
    by_cases hi : z ∈ I
    · exact ⟨z,hz,hi,isMinOn_iff.mp low⟩
    · refine ⟨p,hp,hip,fun y hy => ?_⟩
      have h : w z - r z ≤ w y - r y := isMinOn_iff.mp low y hy
      linarith [edge z hz hi]
  obtain ⟨x,hx,hi,sm⟩ := witness
  refine ⟨x,hx,hi,ge_of_tendsto (limit x hx hi) ?_⟩
  filter_upwards [inside x hx hi] with n hn
  apply (le_div_iff₀ (pos n)).mpr
  have t : (∑ _j : Fin 6, (w x - r x)) ≤
      ∑ j, (w (nearby x n j) - r (nearby x n j)) :=
    Finset.sum_le_sum fun j _ => sm _ (hn j)
  rw [Finset.sum_sub_distrib] at t
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  norm_num at t
  linarith [quadratic x hx hi n]

end PhysicsLab.NestedHorizons
