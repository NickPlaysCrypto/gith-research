import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Topology

namespace PhysicsLab.NestedHorizons

theorem exterior_primitive_stability {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] (view : E → F)
    (B Z dZ : ℝ → E) (a b M δ : ℝ)
    (hab : a ≤ b) (hm : 0 < M)
    (hview : ∀ x y, ‖view x - view y‖ ≤ ‖x - y‖)
    (hc : ContinuousOn Z (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt Z (dZ x) (Ici x) x)
    (h0 : Z a = 0)
    (primitive : ∀ x ∈ Icc a b, ‖B x - Z x‖ = ‖view (B x - Z x)‖)
    (reading : ∀ x ∈ Icc a b, ‖view (B x)‖ ≤ δ)
    (evol : ∀ x ∈ Ico a b, ‖dZ x‖ ≤ 2 * M * ‖B x‖) :
    ‖B b‖ ≤ δ * Real.exp (4*M*(b-a)) := by
  have step : ∀ x ∈ Icc a b, ‖B x‖ ≤ δ + 2 * ‖Z x‖ := by
    intro x hx
    have p := hview (B x) (B x - Z x)
    rw [sub_sub_cancel] at p
    have t := norm_sub_le (view (B x)) (view (B x) - view (B x - Z x))
    rw [sub_sub_cancel, ← primitive x hx] at t
    have s := norm_add_le (B x - Z x) (Z x)
    rw [sub_add_cancel] at s
    linarith [reading x hx]
  have bound : ∀ x ∈ Ico a b, ‖dZ x‖ ≤ 4*M*‖Z x‖ + 2*M*δ := by
    intro x hx
    have h := mul_le_mul_of_nonneg_left (step x ⟨hx.1, hx.2.le⟩) hm.le
    linarith [evol x hx]
  have start : ‖Z a‖ ≤ 0 := by simp [h0]
  have hm4 : 4*M ≠ 0 := by linarith
  have g := norm_le_gronwallBound_of_norm_deriv_right_le hc hd start bound b ⟨hab, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hm4] at g
  have quot : 2*M*δ / (4*M) = δ/2 := by
    apply (div_eq_iff hm4).2
    ring
  rw [quot] at g
  linarith [step b ⟨hab, le_rfl⟩]

theorem exterior_aperture_bound (d L D H : ℝ) (hl : 0 < L) (hd : 0 < D)
    (room : Real.sqrt (D/L) ≤ H)
    (window : ∀ h : ℝ, 0 < h → h ≤ H → d ≤ L*h + D/h) :
    d ≤ 2 * Real.sqrt (L*D) := by
  have pos : 0 < Real.sqrt (D/L) := Real.sqrt_pos.2 (div_pos hd hl)
  have sq := Real.sq_sqrt (div_pos hd hl).le
  have eq : D / Real.sqrt (D/L) = L * Real.sqrt (D/L) := by
    apply (div_eq_iff pos.ne').2
    rw [mul_assoc, ← pow_two, sq, mul_div_cancel₀ _ hl.ne']
  have root : Real.sqrt (L*D) = L * Real.sqrt (D/L) := by
    rw [← Real.sqrt_sq (mul_pos hl pos).le, mul_pow, sq]
    congr 1
    field_simp
  have h := window _ pos room
  rw [eq] at h
  rw [root]
  linarith

theorem exterior_scale_obstruction (gap omega : ℝ → ℝ) (c C : ℝ)
    (hc : 0 < c) (mono : Monotone omega)
    (small : ∀ᶠ w in 𝓝[>] (0 : ℝ), gap w ≤ C*w^2)
    (rate : Tendsto (fun w => omega (C*w^2) / w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), omega (gap w) < c*w := by
  filter_upwards [small, rate.eventually (gt_mem_nhds hc),
    self_mem_nhdsWithin] with w hw hr hp
  exact (mono hw).trans_lt ((div_lt_iff₀ (show 0 < w from hp)).mp hr)

end PhysicsLab.NestedHorizons
