import Observables

/-! Replacing HT by arbitrary fresh finite outcomes, then conditioning labels
by a second rejection step. A conditional result needs positive evidence. -/
noncomputable section
namespace CountSensors
open CountLaw CountFactory CountWords CountBlocks CountSemilinear Finset
open scoped Classical
variable {I A Ω L : Type} [Fintype I] [Fintype A] [Fintype Ω] [Fintype L]

def readings (b : I → Ω → Bool) (s : A → I) (w : A → Ω) : A → Bool :=
  fun i => b (s i) (w i)

def weights (μ : I → Ω → ℝ) (s : A → I) (w : A → Ω) :=
  ∏ i, μ (s i) (w i)

def rate (b : I → Ω → Bool) (μ : I → Ω → ℝ) (i : I) :=
  ∑ o, if b i o then μ i o else 0

omit [Fintype I] in
theorem singleLaw (b : I → Ω → Bool) (μ : I → Ω → ℝ) (h : ∀ i, ∑ o, μ i o = 1)
    (i : I) (r : Bool) :
    (∑ o, if b i o = r then μ i o else 0) = bit (rate b μ i) r := by
  cases r
  · change _ = 1-rate b μ i
    rw [eq_sub_iff_add_eq, rate, ← sum_add_distrib, ← h i]
    apply sum_congr rfl
    intro o _
    cases b i o <;> simp
  · rfl

omit [Fintype I] in
theorem sensorLaw (b : I → Ω → Bool) (μ : I → Ω → ℝ) (h : ∀ i, ∑ o, μ i o = 1)
    (s : A → I) (G : (A → Bool) → ℝ) :
    (∑ w, G (readings b s w) * weights μ s w) =
      ∑ y, G y * prob s (rate b μ) y := by
  have point (y : A → Bool) : prob s (rate b μ) y =
      ∑ w, if readings b s w = y then weights μ s w else 0 := by
    let f : A → Ω → ℝ := fun i o => if b (s i) o = y i then μ (s i) o else 0
    have ef : prob s (rate b μ) y = ∏ i, ∑ o, f i o := by
      unfold prob
      exact prod_congr rfl fun i _ => (singleLaw b μ h (s i) (y i)).symm
    rw [ef, Fintype.prod_sum f]
    apply sum_congr rfl
    intro w _
    simp only [f, Fintype.prod_ite_zero, readings, funext_iff, weights]
  simp_rw [point, mul_sum]
  rw [sum_comm (s := (univ : Finset (A → Bool)))]
  simp [mul_ite]

def trial (μ : I → Ω → ℝ) (s : A → I) (d : (A → Ω) → Option L)
    (g : L → ℝ) (c : ℝ) := ∑ w, (d w).elim c g * weights μ s w

def delay (μ : I → Ω → ℝ) (s : A → I) (d : (A → Ω) → Option L) :=
  trial μ s d (fun _ => 0) 1

/-- Uniform over all sensor distributions, without knowing their parameters.
Take Ω to be a block of readings if an event requires several fresh samples. -/
theorem sensorFactory (a : (I → ℕ) → L) (h : ∀ l, IsSemilinearSet {x | a x = l})
    (b : I → Ω → Bool) :
    ∃ (W : Type) (_ : Fintype W) (s : W → I) (d : (W → Ω) → Option L)
      (R : ℕ), ∀ (μ : I → Ω → ℝ), (∀ i o, 0 ≤ μ i o) → (∀ i, ∑ o, μ i o = 1) →
      ∀ q : ℝ, 0 ≤ q → q < 1 → (∀ i, rate b μ i ≤ q) →
      (∀ n : ℕ, 0 ≤ delay μ s d ^ n ∧ delay μ s d ^ n ≤ (1-(1-q)^R)^n) ∧
      (∀ g : L → ℝ, HasSum (fun n : ℕ => delay μ s d ^ n * trial μ s d g 0)
        (observe a g (rate b μ))) := by
  obtain ⟨H,_,u,T,j,hn,hb,hj⟩ := semilinear a h
  let S := univ.biUnion T
  have hs (h : H) : T h ⊆ S := subset_biUnion_of_mem T (mem_univ h)
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv
    obtain ⟨h,_,hh⟩ := mem_biUnion.mp hv
    exact hn h v hh
  obtain ⟨W,_,s,d,hd⟩ := tickets S u T nz hs hb a j hj
  let D := d ∘ readings b s
  refine ⟨W,inferInstance,s,D,S.card,?_⟩
  intro μ pos tot q _ hq le
  have hp : Good (rate b μ) := by
    intro i
    refine ⟨sum_nonneg ?_, (le i).trans_lt hq⟩
    intro o _
    split
    · exact pos i o
    · exact le_rfl
  have run (g : L → ℝ) (c : ℝ) :
      trial μ s D g c = c * (1-den S (rate b μ)) + observe a g (rate b μ) * den S (rate b μ) :=
    (sensorLaw b μ tot s (fun w => (d w).elim c g)).trans (hd _ hp g c)
  have r : delay μ s D = 1-den S (rate b μ) := by simp [delay, run, observe]
  have hi := denLe S nz _ hp
  rw [r]
  constructor
  · intro n
    exact ⟨pow_nonneg (sub_nonneg.mpr hi) _,pow_le_pow_left₀ (sub_nonneg.mpr hi)
      (sub_le_sub_left (denLower S nz _ hp q hq le) _) n⟩
  · intro g
    simp_rw [run,zero_mul,zero_add]
    exact retry_sum _ _ (denPos S nz _ hp) hi

/-- Rejecting entire fresh runs outside an event recovers conditional scores.
Here E is the evidence probability, B the score restricted to that event. -/
theorem conditional (B E : ℝ) (pos : 0 < E) (hi : E ≤ 1) :
    HasSum (fun n : ℕ => (1-E)^n * B) (B/E) := by
  simpa only [div_mul_cancel₀ _ pos.ne'] using retry_sum E (B/E) pos hi

end CountSensors
