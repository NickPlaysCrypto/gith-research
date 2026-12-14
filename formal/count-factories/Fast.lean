import Branches

/-! Uniform mean theorem in the finite prefix plus independent restart semantics.
A direct answer is charged at zero retries. Each fallback attempt reads exactly
two raw flips per position, including the final successful attempt. -/
noncomputable section
namespace CountFast
open Finset CountLaw CountCaps CountSlices CountSchedule CountFactory CountCost CountBranches
open scoped Classical

variable {I H L W : Type} [Fintype I] [Fintype H] [Fintype W] {N : ℕ}

def output (s : W → I) (d : (I → Fin (N+1)) → (W → Bool × Bool) → Option L)
    (a : (I → ℕ) → L) (x : I → ℝ) (g : L → ℝ) (c : I → Fin (N+1)) (n : ℕ) : ℝ :=
  if ∃ i, (c i).val = N then
    retry s (d c) x ^ n * (prior c (ht x) * attempt s (d c) x g 0)
  else if n = 0 then g (a (lift c)) * prior c (ht x) else 0

def flips (s : W → I) (d : (I → Fin (N+1)) → (W → Bool × Bool) → Option L) (x : I → ℝ) :=
  prefixCost N x + ∑ c : I → Fin (N+1), if ∃ i, (c i).val = N then
    prior c (ht x) * ∑' n : ℕ, retry s (d c) x ^ n * (2 * Fintype.card W) else 0

theorem account (s : W → I) (d : (I → Fin (N+1)) → (W → Bool × Bool) → Option L)
    (x : I → ℝ) (D : ℝ) (hp : 0 < D) (hi : D ≤ 1) (hr : ∀ c, retry s (d c) x = 1-D) :
    flips s d x = mean N (Fintype.card W) x D := by
  have e (c : I → Fin (N+1)) :
      (∑' n : ℕ, retry s (d c) x ^ n * (2 * Fintype.card W)) = 2 * Fintype.card W / D := by
    simp_rw [hr c]
    rw [tsum_mul_right, (hasSum_geometric_of_lt_one (sub_nonneg.mpr hi)
      (show 1-D < 1 by linarith)).tsum_eq, sub_sub_cancel, div_eq_inv_mul]
  unfold flips mean overflow
  simp_rw [e, sum_mul, ite_mul, zero_mul]

theorem exactMean [Finite L] (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ h v, v ∈ T h → v ≠ 0) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (N : ℕ) (A : Type) (_ : Fintype A) (s : A → I)
      (d : (I → Fin (N+1)) → (A → Bool × Bool) → Option L)
      (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ c n, 0 ≤ retry s (d c) x ^ (n : ℕ) ∧ retry s (d c) x ^ n ≤ ρ ^ n) ∧
      (∀ g : L → ℝ, HasSum (fun n : ℕ => ∑ c, output s d a x g c n)
        (observe a g (ht x))) ∧
      flips s d x ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) + ε := by
  let S := univ.biUnion T
  have hs (h : H) : T h ⊆ S := subset_biUnion_of_mem T (mem_univ h)
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv
    obtain ⟨h, _, hh⟩ := mem_biUnion.mp hv
    exact hn h v hh
  let δ : ℝ := (1-1/4)^S.card
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨a₀,b₀,sch⟩ := schedules S u T hs
  obtain ⟨N,budget⟩ := uniform (I := I) a₀ b₀ δ ε pos he
  obtain ⟨A, _, s, hM, hm⟩ := sch N
  choose d hd using fun c => rowTable S u T nz hs hb a j hj s c (hm c)
  refine ⟨N,A,inferInstance,s,d,1-δ,
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)), sub_lt_self 1 pos, ?_⟩
  intro x hx
  obtain ⟨hg,hq⟩ := htBound x hx
  have hl : δ ≤ den S (ht x) := denLower S nz _ hg _ (by norm_num : (1:ℝ)/4 < 1) hq
  have hi := denLe S nz _ hg
  have hp := pos.trans_le hl
  have hr := fun c => (hd c x hx).1
  refine ⟨?_, ?_, ?_⟩
  · intro c n
    rw [hr]
    exact ⟨pow_nonneg (sub_nonneg.mpr hi) _,
      pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub_left hl 1) n⟩
  · intro g
    rw [← recombine a g N _ hg]
    apply hasSum_sum (f := output s d a x g)
    intro c _
    by_cases hc : ∃ i, (c i).val = N
    · unfold output
      simp only [if_pos hc, hr, (hd c x hx).2 g]
      exact CountBlocks.retry_sum _ _ hp hi
    · rw [direct a g c hc _ hg]
      unfold output
      simpa only [if_neg hc] using hasSum_ite_eq (0 : ℕ) (g (a (lift c)) * prior c (ht x))
  · rw [account s d x _ hp hi hr]
    exact budget x hx _ hM _ hl

end CountFast
