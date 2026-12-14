import Sensors

/-! An explicit polynomial bound for the raw history space.
A history contains the prefix and the current attempt. A failed attempt
is discarded before the next one starts. -/
noncomputable section
namespace CountMemory
open CountLaw CountCaps CountSlices CountSchedule CountFactory CountCost CountBranches
open CountFast CountSemilinear Finset
open scoped Classical
variable {I H L : Type} [Fintype I] [Fintype H] [Fintype L]

abbrev History (k N M : ℕ) := Σ n : Fin (2*k*N + 2*M + 1), Fin n.val → Bool

theorem historyBound (k N M A B : ℕ) (h : M ≤ A+B*N) :
    (Fintype.card (History k N M) : ℝ) ≤ (2 * 2^N : ℝ) ^ (4*(k+A+B)) := by
  let length := 2*k*N + 2*M
  have hcard : Fintype.card (History k N M) ≤ 2^length * 2^length := by
    unfold History
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin (length+1), 2^length := by
        apply sum_le_sum
        intro i _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)
      _ = (length+1) * 2^length := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e : length + length ≤ (N+1)*(4*(k+A+B)) := by unfold length; nlinarith
  have hle : Fintype.card (History k N M) ≤ (2 * 2^N) ^ (4*(k+A+B)) := by
    rw [mul_comm 2 (2^N), ← pow_succ, ← pow_mul]
    rw [← pow_add] at hcard
    exact hcard.trans (Nat.pow_le_pow_right (by decide) e)
  exact_mod_cast hle

theorem chooseDepth (K ε : ℝ) (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ N : ℕ, K / 2^N ≤ ε ∧ (2:ℝ)^N ≤ 2*(1+K/ε) := by
  obtain h := pow_unbounded_of_one_lt (K/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨Nat.find h, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact ((div_lt_iff₀ he).mp (Nat.find_spec h)).le
  · cases e : Nat.find h with
    | zero =>
      have := div_nonneg hk he.le
      linarith
    | succ n =>
      have le := le_of_not_gt (Nat.find_min h (m := n) (by omega))
      rw [pow_succ]
      linarith

def fee (k A B : ℕ) (δ : ℝ) := (k:ℝ) * (2 * ((A:ℝ)+B)) / δ

theorem explicitCost (N M A B : ℕ) (hM : M ≤ A+B*N) (D δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ D)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    mean N M x D ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) + fee (Fintype.card I) A B δ / 2^N := by
  apply add_le_add (costBound N x hx)
  have hm : (M : ℝ) ≤ (A+B : ℝ)*2^N := by
    have h : M ≤ (A+B)*2^N := by
      apply hM.trans
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.mul_le_mul_left B Nat.lt_two_pow_self.le)
    exact_mod_cast h
  have hD := hδ.trans_le hd
  calc
    _ ≤ (Fintype.card I : ℝ)*(1/4)^N * (2*((A+B : ℝ)*2^N)/δ) :=
      mul_le_mul (overflowBound N x hx).2
        (div_le_div₀ (by positivity) (by gcongr) hδ hd) (by positivity) (by positivity)
    _ = _ := by
      unfold fee
      rw [one_div, inv_pow, show (4:ℝ)^N = 2^N * 2^N by rw [← mul_pow]; norm_num]
      field_simp

/-- For each partition the constants are fixed before the requested slack.
The history cardinality bounds a raw binary prefix tree with retries. -/
theorem polynomial (a : (I → ℕ) → L)
    (ha : ∀ l, IsSemilinearSet {x | a x = l}) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (A : Type) (_ : Fintype A) (s : A → I)
      (d : (I → Fin (N+1)) → (A → Bool × Bool) → Option L)
      (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      (Fintype.card (History (Fintype.card I) N (Fintype.card A)) : ℝ) ≤
        (4 * (1 + K / ε)) ^ r ∧
      ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ c n, 0 ≤ retry s (d c) x ^ (n : ℕ) ∧ retry s (d c) x ^ n ≤ ρ ^ n) ∧
      (∀ g : L → ℝ, HasSum (fun n : ℕ => ∑ c, output s d a x g c n)
        (observe a g (ht x))) ∧
      flips s d x ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) + ε := by
  obtain ⟨H,_,u,T,j,hn,hb,hj⟩ := semilinear a ha
  let S := univ.biUnion T
  have hs (h : H) : T h ⊆ S := subset_biUnion_of_mem T (mem_univ h)
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv
    obtain ⟨h, _, hh⟩ := mem_biUnion.mp hv
    exact hn h v hh
  let δ : ℝ := (1-1/4)^S.card
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨a₀,b₀,sch⟩ := schedules S u T hs
  let K := fee (Fintype.card I) a₀ b₀ δ
  have hk : 0 ≤ K := by unfold K fee; positivity
  refine ⟨K, 4*(Fintype.card I+a₀+b₀), hk, ?_⟩
  intro ε he
  obtain ⟨N,budget,size⟩ := chooseDepth K ε hk he
  obtain ⟨A, _, s, hM, hm⟩ := sch N
  choose d hd using fun c => rowTable S u T nz hs hb a j hj s c (hm c)
  refine ⟨N,A,inferInstance,s,d,1-δ,
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)), sub_lt_self 1 pos, ?_, ?_⟩
  · exact (historyBound _ _ _ _ _ hM).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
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
    exact (explicitCost _ _ _ _ hM _ _ pos hl x hx).trans (add_le_add le_rfl budget)

end CountMemory
