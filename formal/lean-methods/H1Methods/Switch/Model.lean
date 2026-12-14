import H1Methods.Switch.Glue
import H1Methods.Switch.HigmanPair
import H1Methods.Switch.Higman

/-!
# A nontrivial model of the cyclic Higman relations

Embed two copies of the three-generator chain in one permutation group,
identifying their outer letters in reverse order. The embeddings preserve
nontriviality. By `Switch.Higman.trivial_of_finite_order` the first letter
then has infinite order.
-/

namespace Switch.Model

/-- The four Higman relations hold simultaneously with the first letter nontrivial. -/
theorem exists_quad :
    ∃ (G : Type) (_ : Group G) (a b c d : G),
      a * b * a⁻¹ = b * b ∧ b * c * b⁻¹ = c * c ∧
      c * d * c⁻¹ = d * d ∧ d * a * d⁻¹ = a * a ∧ a ≠ 1 := by
  obtain ⟨G, S, gG, gS, a, b, c, x, z, u, v, hab, hbc, ha, hu, hv, hx, hz, hx', hz'⟩ :=
    HigmanPair.exists_pair
  obtain ⟨f, g, hf, _, h⟩ := Glue.swap u v hu hv
  have hfa : f a = g c := by simpa only [hx, hx'] using h x
  have hfc : f c = g a := by simpa only [hz, hz'] using h z
  refine ⟨Equiv.Perm (G × S), inferInstance, f a, f b, f c, g b, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_inv] using congrArg f hab
  · simpa only [map_mul, map_inv] using congrArg f hbc
  · rw [hfc]
    simpa only [map_mul, map_inv] using congrArg g hab
  · rw [hfa]
    simpa only [map_mul, map_inv] using congrArg g hbc
  · exact fun h1 => ha (hf (h1.trans (map_one f).symm))

end Switch.Model
