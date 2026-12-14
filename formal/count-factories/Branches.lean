import Schedule
import Budget

/-! Compiling a table for every possible prefix with the same schedule and
the same positive acceptance probability, including at boundary parameters. -/
noncomputable section
namespace CountBranches
open Finset CountLaw CountCaps CountWords CountFactory CountSlices CountSchedule CountCost
open scoped Classical

variable {I H L W : Type} [Fintype I] [Fintype H] [Fintype W] {N : ℕ}

theorem marginal (a : (I → ℕ) → L) (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) :
    sliced a (fun _ => 1) c p = prior c p := by
  simpa [sliced, ite_mul] using
    (priorLaw N p hp (fun z => if z = c then (1:ℝ) else 0)).tsum_eq

theorem interior (c : I → Fin (N+1)) (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) :
    0 < prior c p := by
  have h : Good p := fun i => ⟨(hp i).1.le, (hp i).2⟩
  rw [prefixMass _ _ h]
  apply prod_pos
  intro i _
  apply mul_pos (pow_pos (hp i).1 _)
  split
  · exact one_pos
  · exact sub_pos.mpr (hp i).2

theorem weighted (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (nz : ∀ v ∈ S, v ≠ 0) (hs : ∀ h, T h ⊆ S) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) (g : L → ℝ) :
    prior c p * (∑ y : Σ h, T h → Fin (N+1), g (j y.1) * demand S u T c (some y) p) =
      sliced a g c p * den S p := by
  rw [Fintype.sum_sigma, sliceEq u T (fun h v hv => nz v (hs h hv)) hb a j hj _ _ p hp]
  simp_rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro b _
  exact taskEq S (u h) (T h) nz (hs h) b c p hp (g (j h))

theorem rowTable (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (nz : ∀ v ∈ S, v ≠ 0) (hs : ∀ h, T h ⊆ S) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (s : W → I) (c : I → Fin (N+1))
    (hm : ∀ z : Row T N, ∃ n, ∀ p, mass s n p = demand S u T c z p) :
    ∃ d : (W → Bool × Bool) → Option L,
      ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        retry s d x = 1-den S (ht x) ∧
        ∀ g : L → ℝ, prior c (ht x) * attempt s d x g 0 =
          sliced a g c (ht x) * den S (ht x) := by
  choose n hn using hm
  have htgt := weighted S u T nz hs hb a j hj c
  have bal : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → ∑ l, mass s (n l) p = 1 := by
    intro p hp
    have hg : Good p := fun i => ⟨(hp i).1.le, (hp i).2⟩
    have h := htgt p hg (fun _ => 1)
    rw [marginal _ _ _ hg] at h
    have e := mul_left_cancel₀ (interior c p hp).ne' h
    simp only [one_mul] at e
    rw [Fintype.sum_option]
    simp only [hn]
    rw [e, demand]
    ring
  obtain ⟨d,hd⟩ := realize s n bal
  let k := fun y : (Σ h, T h → Fin (N+1)) => j y.1
  let D := fun b : W → Bool × Bool => (d (matchHT ∘ b)).map k
  refine ⟨D, ?_⟩
  intro x hx
  have eq (g : L → ℝ) (r : ℝ) :
      attempt s D x g r = r * (1-den S (ht x)) +
        ∑ y : Σ h, T h → Fin (N+1), g (j y.1) * demand S u T c (some y) (ht x) := by
    have h (z : Row T N) : (z.map k).elim r g = z.elim r (g ∘ k) := by cases z <;> rfl
    have hr := rawLaw s x (fun w => (d w).elim r (g ∘ k))
    unfold attempt D
    simp_rw [h]
    rw [hr, hd (ht x) (fun z => z.elim r (g ∘ k)), Fintype.sum_option]
    simp_rw [hn]
    rfl
  constructor
  · simp [retry, eq]
  · intro g
    rw [eq, zero_mul, zero_add]
    exact htgt _ (htBound x hx).1 g

theorem direct (a : (I → ℕ) → L) (g : L → ℝ) (c : I → Fin (N+1))
    (hc : ¬ ∃ i, (c i).val = N) (p : I → ℝ) (hp : Good p) :
    sliced a g c p = g (a (lift c)) * prior c p := by
  have eq (v : I → ℕ) (hv : clip N v = c) : v = lift c := by
    funext i
    have e : min (v i) N = (c i).val := congrArg Fin.val (congrFun hv i)
    have ne : (c i).val ≠ N := fun h => hc ⟨i,h⟩
    change v i = (c i).val
    omega
  have h := (priorLaw N p hp (fun z => if z = c then g (a (lift c)) else 0)).tsum_eq
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  rw [← h]
  unfold sliced
  apply tsum_congr
  intro v
  split_ifs with he
  · rw [eq v he]
  · simp

theorem recombine [Finite L] (a : (I → ℕ) → L) (g : L → ℝ) (N : ℕ)
    (p : I → ℝ) (hp : Good p) :
    (∑ c : I → Fin (N+1), sliced a g c p) = observe a g p := by
  let f := fun c v => (if clip N v = c then g (a v) else 0) * law p v
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun i => ‖g i‖)
  have h (c : I → Fin (N+1)) : Summable (f c) := by
    apply Summable.of_norm_bounded ((normalized p hp).summable.mul_left (max M 0))
    intro v
    unfold f
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ law p v from
      mul_nonneg (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i).2.le))
      (prod_nonneg (fun i _ => pow_nonneg (hp i).1 _)))]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg
      (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i).2.le))
      (prod_nonneg (fun i _ => pow_nonneg (hp i).1 _)))
    split
    · exact le_max_of_le_left (hM (Set.mem_range_self (a v)))
    · simp
  have hsum := hasSum_sum (s := univ) (f := f) (a := fun c => sliced a g c p)
    (fun c _ => (h c).hasSum)
  simpa [f, ite_mul, observe] using hsum.tsum_eq.symm

end CountBranches
