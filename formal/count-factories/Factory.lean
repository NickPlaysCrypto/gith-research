import Geometric

/-! Exact deterministic synthesis from a disjoint, exhaustive family of simple pieces.
The sampler does not depend on the bias, the postprocessing function or a tail cutoff. -/
noncomputable section
namespace CountFactory
open Finset CountWords CountLaw CountBlocks
open scoped Classical

variable {I H L W : Type} [Fintype I] [Fintype H] [Fintype W]

theorem monBoth (v : I → ℕ) : Both (mon v) :=
  bothProd univ (fun i p => p i ^ v i) (fun i _ => bothPow (bothVar i) _)

theorem stopBoth : Both (stop (I := I)) :=
  bothProd univ (fun i p => 1 - p i) (fun i _ => bothCompl (bothVar i))

theorem denBoth (S : Finset (I → ℕ)) : Both (den S) :=
  bothProd S (fun v p => 1 - mon v p) (fun v _ => bothCompl (monBoth v))

theorem denPos (S : Finset (I → ℕ)) (hn : ∀ v ∈ S, v ≠ 0)
    (p : I → ℝ) (hp : Good p) : 0 < den S p :=
  prod_pos (fun v hv => sub_pos.mpr (monGood p hp v (hn v hv)).2)

theorem denLe (S : Finset (I → ℕ)) (hn : ∀ v ∈ S, v ≠ 0)
    (p : I → ℝ) (hp : Good p) : den S p ≤ 1 :=
  prod_le_one (fun v hv => sub_nonneg.mpr (monGood p hp v (hn v hv)).2.le)
    (fun v hv => sub_le_self _ (monGood p hp v (hn v hv)).1)

theorem denLower (S : Finset (I → ℕ)) (hn : ∀ v ∈ S, v ≠ 0)
    (p : I → ℝ) (hp : Good p) (q : ℝ) (hq : q < 1) (h : ∀ i, p i ≤ q) :
    (1-q)^S.card ≤ den S p := by
  rw [← prod_const (s := S)]
  exact prod_le_prod (fun _ _ => sub_nonneg.mpr hq.le)
    (fun v hv => sub_le_sub_left (monSmall p hp v (hn v hv) q h).2 _)

def ticket (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ)) :
    Option H → (I → ℝ) → ℝ
  | none, p => 1-den S p
  | some h, p => stop p * mon (u h) p * den (S \ T h) p

omit [Fintype H] in
theorem ticketMass (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ v ∈ S, v ≠ 0) (hs : ∀ h, T h ⊆ S)
    (p : I → ℝ) (hp : Good p) (h : H) :
    ticket S u T (some h) p = piece (u h) (T h) p * den S p := by
  apply clear_piece S (T h) (hs h) (fun v => 1 - mon v p)
  change piece (u h) (T h) p * den (T h) p = _
  have pos := denPos (T h) (fun v h' => hn v (hs h h')) p hp
  rw [piece, mul_assoc, inv_mul_cancel₀ pos.ne', mul_one]

theorem tickets (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ v ∈ S, v ≠ 0) (hs : ∀ h, T h ⊆ S) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h) :
    ∃ (A : Type) (_ : Fintype A) (s : A → I) (d : (A → Bool) → Option L),
      ∀ (p : I → ℝ), Good p → ∀ (g : L → ℝ) (c : ℝ),
      (∑ w, (d w).elim c g * prob s p w) =
        c * (1-den S p) + observe a g p * den S p := by
  have v : ∀ h, Virtual (ticket S u T h) := by
    rintro (_ | h)
    · exact (denBoth S).2
    · exact (bothMul (bothMul stopBoth (monBoth (u h))) (denBoth (S \ T h))).1
  have imp := integrate u T (fun h v hv => hn v (hs h hv)) hb a j hj
  have bal : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ h, ticket S u T h p) = 1 := by
    intro p hp
    have hg : Good p := fun i => ⟨(hp i).1.le, (hp i).2⟩
    have norm := imp (fun _ => 1) p hg
    simp only [observe, one_mul, (normalized p hg).tsum_eq] at norm
    rw [Fintype.sum_option]
    simp_rw [ticketMass S u T hn hs p hg]
    rw [← sum_mul, ← norm, ticket]
    ring
  obtain ⟨A, _, s, d, hd⟩ := table _ v bal
  refine ⟨A, inferInstance, s, fun w => (d w).map j, ?_⟩
  intro p hp g c
  have e (z : Option H) : (z.map j).elim c g = z.elim c (g ∘ j) := by cases z <;> rfl
  simp_rw [e]
  rw [hd p (fun z => z.elim c (g ∘ j)), Fintype.sum_option, imp g p hp]
  simp_rw [ticketMass S u T hn hs p hp, ← mul_assoc, ← sum_mul]
  rfl

def ht (x : I → ℝ) (i : I) := x i * (1 - x i)
def matchHT (b : Bool × Bool) : Bool := b.1 && !b.2
def raw (s : W → I) (x : I → ℝ) (b : W → Bool × Bool) :=
  ∏ i, bit (x (s i)) (b i).1 * bit (x (s i)) (b i).2

theorem htLaw (x : ℝ) (c : Bool) :
    (∑ b : Bool × Bool, if matchHT b = c then bit x b.1 * bit x b.2 else 0) =
      bit (x * (1-x)) c := by
  cases c <;> simp [Fintype.sum_prod_type, bit, matchHT]
  ring

omit [Fintype I] in
theorem rawLaw (s : W → I) (x : I → ℝ) (g : (W → Bool) → ℝ) :
    (∑ b, g (matchHT ∘ b) * raw s x b) = ∑ w, g w * prob s (ht x) w := by
  have point (w : W → Bool) : prob s (ht x) w =
      ∑ b, if matchHT ∘ b = w then raw s x b else 0 := by
    let f : W → Bool × Bool → ℝ := fun i b =>
      if matchHT b = w i then bit (x (s i)) b.1 * bit (x (s i)) b.2 else 0
    have ef : prob s (ht x) w = ∏ i, ∑ b, f i b := by simp [prob, ht, f, htLaw]
    rw [ef, Fintype.prod_sum f]
    apply sum_congr rfl
    intro b _
    split_ifs with h
    · subst w
      simp [f, raw]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (by simp [f, show matchHT (b i) ≠ w i from hi])
  simp_rw [point, mul_sum]
  rw [sum_comm (s := (univ : Finset (W → Bool)))]
  simp [mul_ite]

omit [Fintype I] in
theorem htBound (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Good (ht x) ∧ ∀ i, ht x i ≤ 1/4 := by
  have hi (i : I) : ht x i ≤ 1/4 := by unfold ht; nlinarith [sq_nonneg (x i - 1/2)]
  exact ⟨fun i => ⟨mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2),
    (hi i).trans_lt (by norm_num)⟩, hi⟩

def attempt (s : W → I) (d : (W → Bool × Bool) → Option L)
    (x : I → ℝ) (g : L → ℝ) (c : ℝ) :=
  ∑ b, (d b).elim c g * raw s x b

def retry (s : W → I) (d : (W → Bool × Bool) → Option L) (x : I → ℝ) :=
  attempt s d x (fun _ => 0) 1

/-- A single table of raw pairs implements every real observable of the label,
including at deterministic biases. The exponential tail is uniform over x. -/
theorem synthesize (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ h v, v ∈ T h → v ≠ 0) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h) :
    ∃ (A : Type) (_ : Fintype A) (s : A → I) (d : (A → Bool × Bool) → Option L)
      (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n : ℕ, 0 ≤ retry s d x ^ n ∧ retry s d x ^ n ≤ ρ ^ n) ∧
      ∀ g : L → ℝ, HasSum (fun n : ℕ => retry s d x ^ n * attempt s d x g 0)
        (observe a g (ht x)) := by
  let S := univ.biUnion T
  have hs (h : H) : T h ⊆ S := subset_biUnion_of_mem T (mem_univ h)
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv
    obtain ⟨h, _, hh⟩ := mem_biUnion.mp hv
    exact hn h v hh
  obtain ⟨A, _, s, d, hd⟩ := tickets S u T nz hs hb a j hj
  let D := fun b : A → Bool × Bool => d (matchHT ∘ b)
  refine ⟨A, inferInstance, s, D, 1-(1-1/4)^S.card,
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_lt_self 1 (by positivity), ?_⟩
  intro x hx
  obtain ⟨hp,hq⟩ := htBound x hx
  have run (g : L → ℝ) (c : ℝ) :
      attempt s D x g c = c * (1-den S (ht x)) + observe a g (ht x) * den S (ht x) :=
    (rawLaw s x (fun w => (d w).elim c g)).trans (hd _ hp g c)
  have r : retry s D x = 1-den S (ht x) := by simp [retry, run, observe]
  have hi := denLe S nz (ht x) hp
  rw [r]
  constructor
  · intro n
    have hlo := sub_nonneg.mpr hi
    exact ⟨pow_nonneg hlo n, pow_le_pow_left₀ hlo
      (sub_le_sub_left (denLower S nz _ hp _ (by norm_num : (1:ℝ)/4 < 1) hq) _) n⟩
  · intro g
    simp_rw [run, zero_mul, zero_add]
    exact retry_sum _ _ (denPos S nz _ hp) hi

end CountFactory
