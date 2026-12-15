import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open scoped NNReal
namespace PhysicsLab.NestedHorizons

theorem winding_rank (a b c d : ℤ) :
    (a*c)*(b*d) - (a*d)*(b*c) = 0 := by
  ring

theorem invariant_kernel {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (evolve : V →+ V) (observe : V →+ W) :
    (∀ x y, observe x = observe y → observe (evolve x) = observe (evolve y)) ↔
    (∀ z, observe z = 0 → observe (evolve z) = 0) := by
  constructor
  · intro h z hz
    simpa only [map_zero] using h z 0 (by rw [hz, map_zero])
  · intro h x y he
    have hz := h (x-y) (by rw [map_sub, he, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at hz

theorem phase_bijection {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {K : ℝ≥0} (g : E → E) (hg : ContractingWith K g) :
    Function.Bijective (fun x => x + g x) := by
  rw [Function.bijective_iff_existsUnique]
  intro y
  have h : ContractingWith K (fun x => y - g x) := by
    refine ⟨hg.1, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (y - g u) (y - g v) ≤ _
    rw [dist_eq_norm, show y - g u - (y - g v) = g v - g u by abel, ← dist_eq_norm, dist_comm]
    exact hg.dist_le_mul u v
  refine ⟨_, (sub_eq_iff_eq_add.mp h.fixedPoint_isFixedPt.eq).symm, ?_⟩
  intro x hx
  exact h.fixedPoint_unique (sub_eq_iff_eq_add.mpr hx.symm)

theorem phase_deck {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {K : ℝ≥0} (g : E → E) (hg : ContractingWith K g)
    (p : E) (period : ∀ x, g (x+p) = g x) (x y : E) :
    x + g x = y + g y + p ↔ x = y + p := by
  have step : y + p + g (y+p) = y + g y + p := by rw [period, add_right_comm]
  rw [← step]
  exact (phase_bijection g hg).1.eq_iff

end PhysicsLab.NestedHorizons
