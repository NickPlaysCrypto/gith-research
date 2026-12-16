import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter Topology

namespace PhysicsLab.NestedHorizons

theorem ordered_memory_kernel (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1/(a^5*b) + 1/(4*a*b^5) - 1/(4*a^2*b^4) + (c-1)/(4*a^3*b^3))
      - 2*(48/(a^5*b) + 24/(a^4*b^2) + 8/(a^3*b^3))/96 =
    1/(4*a*b^5) - 1/(4*a^2*b^4) - 1/(2*a^4*b^2) + (c-5/3)/(4*a^3*b^3) := by
  field_simp
  ring

theorem geometric_memory_obstruction (r A B C D E : ℝ) (hr : 1 < r) (ha : A ≠ 0) :
    ∃ i : ℕ, i ≤ 4 ∧
      A * (r^i)^3 + B * (r^i)^2 + (C + D * (i : ℝ)) * r^i + E ≠ 0 := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  norm_num at h0 h1 h2 h3 h4
  have hz : A * (r^3-1) * (r^3-r)^2 * (r^3-r^2) = 0 := by
    linear_combination r^4 * h0 - (r^2+2*r^3+r^4) * h1 +
      (2*r + 2*r^2 + 2*r^3) * h2 - (1+2*r+r^2) * h3 + h4
  have hp : 0 < r := by linarith
  have hs : r < r^2 := by nlinarith
  have ht : r^2 < r^3 := by nlinarith [mul_lt_mul_of_pos_left hs hp]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (by linarith : r^3-1 ≠ 0))
    (pow_ne_zero 2 (by linarith : r^3-r ≠ 0))) (by linarith : r^3-r^2 ≠ 0)) hz

theorem exact_clock_fiber {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (C : E → F) (D : E → ℝ) (c : E →L[ℝ] F) (d : E →L[ℝ] ℝ) (x v : E)
    (hc : HasStrictFDerivAt C c x) (hd : HasStrictFDerivAt D d x)
    (onto : Function.Surjective c) (invisible : c v = 0) (visible : d v ≠ 0)
    (U : Set E) (hu : U ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∃ y ∈ U, C y = C x ∧ D y = D x + t := by
  have surj : Function.Surjective (c.prod d) := by
    rintro ⟨b, a⟩
    obtain ⟨u,eq⟩ := onto b
    refine ⟨u + ((a - d u) / d v) • v, ?_⟩
    apply Prod.ext
    · change c _ = b
      simp [eq, invisible]
    · change d _ = a
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ visible]
      ring
  have hn : (fun y => (C y, D y)) '' U ∈ 𝓝 (C x, D x) := by
    rw [← (hc.prodMk hd).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)]
    exact Filter.image_mem_map hu
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, pos, ?_⟩
  intro t ht
  have hb : (C x, D x + t) ∈ Metric.ball (C x, D x) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, pos]
  obtain ⟨y,hy,he⟩ := sub hb
  exact ⟨y,hy,congrArg Prod.fst he,congrArg Prod.snd he⟩

end PhysicsLab.NestedHorizons
