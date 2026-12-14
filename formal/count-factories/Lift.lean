import Output
import Graph

/-! Remove the raw coin substitution without an inverse choice in the graph.
All raw preimages in a small closed box give the same requested output.
Its image contains a nonempty open box, even around a fair coin. -/
noncomputable section
namespace CountLift
open CountLaw CountFactory CountOutput CountAxis
open scoped Classical

variable {I Q Γ J : Type} [Fintype I]

theorem interval (c h : ℝ) (hh : 0 < h) :
    ∃ lo : ℝ, lo < c*(1-c) ∧ ∀ z ∈ Set.Ioo lo (c*(1-c)),
      ∃ t : ℝ, |t-c| ≤ h ∧ t*(1-t)=z := by
  let f : ℝ → ℝ := fun t => t*(1-t)
  have hf : Continuous f := by unfold f; fun_prop
  rcases le_total (2*c) 1 with left|right
  · refine ⟨f (c-h), ?_, ?_⟩
    · unfold f
      nlinarith [mul_nonneg (sub_nonneg.mpr left) hh.le]
    intro z hz
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show c-h ≤ c by linarith)
      hf.continuousOn (Set.Ioo_subset_Icc_self hz)
    exact ⟨t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,e⟩
  · refine ⟨f (c+h), ?_, ?_⟩
    · unfold f
      nlinarith [mul_nonneg (sub_nonneg.mpr right) hh.le]
    intro z hz
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (show c ≤ c+h by linarith)
      hf.continuousOn (Set.Ioo_subset_Icc_self hz)
    exact ⟨t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,e⟩

def box (c : I → ℝ) (h : ℝ) : Set (I → ℝ) := {x | ∀ i, |x i - c i| ≤ h}

theorem localBox (U : Set (I → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ (c : I → ℝ) (h : ℝ) (D : Set (I → ℝ)), box c h ⊆ U ∧ D.Nonempty ∧ IsOpen D ∧ D ⊆ ht '' box c h := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨ε,he,hsub⟩ := Metric.isOpen_iff.mp hu c hc
  choose lo hlo hit using fun i => interval (c i) (ε/2) (half_pos he)
  refine ⟨c,ε/2,Set.univ.pi (fun i => Set.Ioo (lo i) (ht c i)), ?_, ?_,
    isOpen_set_pi (Set.finite_univ) (fun _ _ => isOpen_Ioo), ?_⟩
  · intro x hx
    apply hsub
    rw [Metric.mem_ball,dist_pi_lt_iff he]
    intro i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hx i) (half_lt_self he)
  · apply Set.pi_nonempty_iff.mpr
    intro i
    obtain ⟨z,hz⟩ := Set.nonempty_Ioo.mpr (hlo i)
    exact ⟨z,fun _ => hz⟩
  · intro z hz
    choose x hbox heq using fun i => hit i (z i) (hz i (Set.mem_univ i))
    exact ⟨x,hbox,funext heq⟩

def series (a : (I → ℕ) → J) (j : J) (z : I → ℝ) :=
  ∑' v, pay j (a v) * mon v z

theorem normalize (a : (I → ℕ) → J) (j : J) (z : I → ℝ) :
    observe a (pay j) z = stop z * series a j z := by
  unfold observe law series
  rw [← tsum_mul_left]
  exact tsum_congr fun v => mul_left_comm _ _ _

variable [Fintype Q] [Fintype J]
variable (r : Step Q Γ J) (arm : Q → Γ → Option I) (q : Q ⊕ J) (w : List Γ) (j : J)

/-- Quantified graph in the geometric variables. -/
def lifted (c : I → ℝ) (h : ℝ) (z : I → ℝ) (y : ℝ) : Prop :=
  ∃ x ∈ box c h, ht x = z ∧ graph r arm x q w j (stop z * y)

/-- The only hypothesis on the program is correctness on a nonempty open
set of biases inside the cube. No almost-sure termination assumption is needed
to treat an individual label. -/
theorem seriesGraph (a : (I → ℕ) → J) (U : Set (I → ℝ)) (hu : IsOpen U)
    (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x)
    (lawful : ∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x)) :
    ∃ (c : I → ℝ) (h : ℝ) (D : Set (I → ℝ)), D.Nonempty ∧ IsOpen D ∧
      ∀ z ∈ D, Good z ∧ ∀ y, lifted r arm q w j c h z y ↔ y = series a j z := by
  obtain ⟨c,h,D,hsub,hd,ho,hi⟩ := localBox U hu hne
  refine ⟨c,h,D,hd,ho,?_⟩
  intro z hz
  obtain ⟨x,hx,he⟩ := hi hz
  have hg : Good z := he ▸ (htBound x (hcube x (hsub hx))).1
  have hp : 0 < stop z := Finset.prod_pos (fun i _ => sub_pos.mpr (hg i).2)
  refine ⟨hg,fun y => ?_⟩
  constructor
  · rintro ⟨u,hub,hu',hy⟩
    rw [graphIff r arm u (hcube u (hsub hub)),lawful u (hsub hub),hu',normalize] at hy
    exact mul_left_cancel₀ hp.ne' hy
  · rintro rfl
    refine ⟨x,hx,he,?_⟩
    rw [graphIff r arm x (hcube x (hsub hx)),lawful x (hsub hx),he,normalize]

end CountLift
