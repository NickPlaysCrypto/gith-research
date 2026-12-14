import Algebraic

/-! Recover coefficients from vanishing on any open region in the positive
unit cube. Separate one coordinate at a time by varying its multiplicative
factor near one and applying one-variable analytic uniqueness. -/
noncomputable section
namespace CountUnique
open CountLaw Filter Topology FormalMultilinearSeries
open scoped Classical NNReal ENNReal

theorem scalar (c : ℕ → ℝ) (r : ℝ) (hr : 1 < r)
    (hs : Summable (fun n => c n * r ^ n))
    (hz : ∀ᶠ t : ℝ in 𝓝 1, ∑' n, c n * t ^ n = 0) (m : ℕ) : c m = 0 := by
  let p := ofScalars ℝ c
  have hr0 : 0 < r := by linarith
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]
    apply p.le_radius_of_summable
    apply hs.norm.congr
    intro n
    simp [p,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos hr0]
  have h := p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hr0).trans_le hrad)
  have ha : AnalyticOnNhd ℝ p.sum (Metric.ball (0 : ℝ) r) := by
    apply h.analyticOnNhd.mono
    intro t ht
    rw [Metric.mem_eball,edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr (Metric.mem_ball.mp ht)).trans_le hrad
  have ev : p.sum =ᶠ[𝓝 1] (0 : ℝ → ℝ) := by
    filter_upwards [hz] with t ht
    simpa only [p,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul,Pi.zero_apply] using ht
  have hon := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℝ) r).isPreconnected (by simpa using hr : (1 : ℝ) ∈ Metric.ball 0 r) ev
  have he : p.sum =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr0] with t ht
    exact hon ht
  have hh : p = 0 := (h.hasFPowerSeriesAt.congr he).eq_zero
  have e : ‖p m‖ = 0 := by rw [hh]; simp
  simpa only [p,ofScalars_norm,norm_eq_zero] using e

variable {I : Type} [Fintype I]
def scale (x : I → ℝ) (i : I) (t : ℝ) (j : I) := x j * if i=j then t else 1

theorem monoScale (x : I → ℝ) (i : I) (t : ℝ) (v : I →₀ ℕ) :
    mon v (scale x i t) = mon v x * t ^ v i := by
  unfold mon scale
  simp_rw [mul_pow,Finset.prod_mul_distrib,ite_pow,one_pow]
  simp

theorem isolate (a : (I →₀ ℕ) → ℝ)
    (hs : ∀ x, Good x → Summable (fun v => a v * mon v x))
    (D : Set (I → ℝ)) (ho : IsOpen D) (hg : ∀ x ∈ D, Good x)
    (hz : ∀ x ∈ D, ∑' v, a v * mon v x = 0) (i : I) (m : ℕ) (x : I → ℝ) (hx : x ∈ D) :
    ∑' v : I →₀ ℕ, (if v i = m then a v else 0) * mon v x = 0 := by
  let g : (I →₀ ℕ) → ℕ := fun v => v i
  let c := fun n => ∑' v : ↥(g ⁻¹' {n}), a v.val * mon v.val x
  have slice (t : ℝ) (ht : Good (scale x i t)) :
      HasSum (fun n => c n * t ^ n) (∑' v, a v * mon v (scale x i t)) := by
    apply ((hs _ ht).hasSum.tsum_fiberwise g).congr_fun
    intro n
    unfold c
    rw [← tsum_mul_right]
    apply tsum_congr
    intro v
    have e : v.val i = n := v.property
    rw [monoScale,e,mul_assoc]
  have sc : Continuous (scale x i) := by
    apply continuous_pi
    intro j
    by_cases e : i=j <;> simp [scale,e] <;> fun_prop
  have he : scale x i 1 = x := by ext j; simp [scale]
  have near : ∀ᶠ t in 𝓝 1, scale x i t ∈ D := sc.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (he.symm ▸ hx))
  obtain ⟨r,hrr,hd⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have hc : c m = 0 := by
    apply scalar c r hrr (slice r (hg _ hd)).summable _ m
    filter_upwards [near] with t ht
    exact (slice t (hg _ ht)).tsum_eq.trans (hz _ ht)
  unfold c at hc
  rw [tsum_subtype (g ⁻¹' {m}) (fun v => a v * mon v x)] at hc
  simpa only [Set.indicator,g,Set.mem_preimage,Set.mem_singleton_iff,ite_mul,zero_mul] using hc

theorem unique (a : (I →₀ ℕ) → ℝ)
    (hs : ∀ x, Good x → Summable (fun v => a v * mon v x))
    (D : Set (I → ℝ)) (hd : D.Nonempty) (ho : IsOpen D) (hg : ∀ x ∈ D, Good x)
    (hz : ∀ x ∈ D, ∑' v, a v * mon v x = 0) (u : I →₀ ℕ) : a u = 0 := by
  let mask (s : Finset I) (v : I →₀ ℕ) := if ∀ i ∈ s, v i = u i then a v else 0
  have restr (s : Finset I) (x : I → ℝ) (hx : x ∈ D) :
      ∑' v, mask s v * mon v x = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty => simpa [mask] using hz x hx
    | @insert i s _ ih =>
      have sm (z : I → ℝ) (hp : Good z) : Summable (fun v => mask s v * mon v z) := by
        apply ((hs z hp).indicator {v | ∀ j ∈ s, v j = u j}).congr
        intro v
        simp only [mask,Set.indicator,Set.mem_ofPred_eq,ite_mul,zero_mul]
      have step := isolate (mask s) sm D ho hg ih i (u i) x hx
      simpa only [mask,Finset.forall_mem_insert,ite_and] using step
  obtain ⟨y,hy⟩ := hd
  obtain ⟨ε,he,hub⟩ := Metric.isOpen_iff.mp ho y hy
  let x := fun i => y i + ε/2
  have hx : x ∈ D := by
    apply hub
    rw [Metric.mem_ball,dist_pi_lt_iff he]
    intro i
    simp only [x,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact half_lt_self he
  have pos : 0 < mon u x := Finset.prod_pos fun i _ =>
    pow_pos (add_pos_of_nonneg_of_pos (hg y hy i).1 (half_pos he)) _
  have e := restr Finset.univ x hx
  rw [tsum_eq_single u] at e
  · exact (mul_eq_zero.mp (by simpa [mask] using e : a u * mon u x = 0)).resolve_right pos.ne'
  · intro v hv
    have no : ¬ ∀ i ∈ (Finset.univ : Finset I), v i = u i :=
      fun h => hv (Finsupp.ext fun i => h i (Finset.mem_univ i))
    rw [show mask Finset.univ v = 0 from if_neg no,zero_mul]

end CountUnique
