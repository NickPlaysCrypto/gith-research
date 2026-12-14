import Blocks

/-! Finite schedules, closed under independent product and padding. -/
noncomputable section
namespace CountWords
open Finset CountBlocks
open scoped Classical

variable {I W V L : Type} [Fintype W] [Fintype V]

def bit (p : ℝ) (b : Bool) := if b then p else 1-p

def prob (s : W → I) (p : I → ℝ) (w : W → Bool) : ℝ :=
  ∏ a, bit (p (s a)) (w a)

theorem total (s : W → I) (p : I → ℝ) : ∑ w, prob s p w = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (κ := fun _ : W => Bool) (fun a b => bit (p (s a)) b)]
  simp [bit]

def mass (s : W → I) (n : (W → Bool) → ℕ) (p : I → ℝ) : ℝ :=
  ∑ w, (n w : ℝ) * prob s p w

theorem unitMass (s : W → I) (p : I → ℝ) : mass s (fun _ => 1) p = 1 := by
  simpa [mass] using total s p

theorem joinMass (s : W → I) (t : V → I) (n : (W → Bool) → ℕ)
    (m : (V → Bool) → ℕ) (p : I → ℝ) :
    mass (Sum.elim s t) (fun w => n (w ∘ Sum.inl) * m (w ∘ Sum.inr)) p =
      mass s n p * mass t m p := by
  unfold mass
  let _ : DecidableEq (W ⊕ V) := fun a b => Classical.propDecidable (a = b)
  refine ((Equiv.sumArrowEquivProdArrow W V Bool).symm.sum_comp
        (fun w => ((n (w ∘ Sum.inl) * m (w ∘ Sum.inr) : ℕ) : ℝ) * prob (Sum.elim s t) p w)).symm.trans ?_
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  change ((n a * m b : ℕ) : ℝ) * _ = _
  simp only [Nat.cast_mul, prob, Fintype.prod_sum_type,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Sum.elim_inl, Sum.elim_inr]
  ring

theorem padLeft (s : W → I) (t : V → I) (n : (W → Bool) → ℕ) (p : I → ℝ) :
    mass (Sum.elim s t) (fun w => n (w ∘ Sum.inl)) p = mass s n p := by
  simpa only [mul_one, unitMass] using joinMass s t n (fun _ => 1) p

theorem padRight (s : W → I) (t : V → I) (m : (V → Bool) → ℕ) (p : I → ℝ) :
    mass (Sum.elim s t) (fun w => m (w ∘ Sum.inr)) p = mass t m p := by
  simpa only [one_mul, unitMass] using joinMass s t (fun _ => 1) m p

def Virtual (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (s : W → I) (n : (W → Bool) → ℕ), ∀ p, mass s n p = f p

theorem constant (n : ℕ) : Virtual (I := I) (fun _ => n) := by
  refine ⟨Empty, inferInstance, Empty.elim, fun _ => n, fun p => ?_⟩
  rw [mass, ← mul_sum, total, mul_one]

theorem literal (i : I) (b : Bool) : Virtual (fun p => bit (p i) b) := by
  let w : Unit → Bool := fun _ => b
  refine ⟨Unit, inferInstance, fun _ => i, fun u => if u = w then 1 else 0, ?_⟩
  intro p
  simp [mass, ite_mul, prob, w]

variable {f g : (I → ℝ) → ℝ}

theorem vmul (hf : Virtual f) (hg : Virtual g) : Virtual (fun p => f p * g p) := by
  obtain ⟨A, _, s, n, hn⟩ := hf
  obtain ⟨B, _, t, m, hm⟩ := hg
  refine ⟨A ⊕ B, inferInstance, Sum.elim s t, fun w => n (w ∘ Sum.inl) * m (w ∘ Sum.inr), ?_⟩
  intro p
  rw [joinMass, hn, hm]

theorem vadd (hf : Virtual f) (hg : Virtual g) : Virtual (fun p => f p + g p) := by
  obtain ⟨A, _, s, n, hn⟩ := hf
  obtain ⟨B, _, t, m, hm⟩ := hg
  refine ⟨A ⊕ B, inferInstance, Sum.elim s t, fun w => n (w ∘ Sum.inl) + m (w ∘ Sum.inr), ?_⟩
  intro p
  change _ = f p + g p
  rw [← hn, ← hm, ← padLeft s t n, ← padRight s t m]
  simp [mass, add_mul, sum_add_distrib]

def Both (f : (I → ℝ) → ℝ) : Prop := Virtual f ∧ Virtual (fun p => 1 - f p)

theorem bothMul (hf : Both f) (hg : Both g) : Both (fun p => f p * g p) := by
  refine ⟨vmul hf.1 hg.1, ?_⟩
  convert vadd hf.2 (vmul hf.1 hg.2) using 1
  ext p
  ring

theorem bothOne : Both (I := I) (fun _ => 1) := by
  constructor
  · simpa using (constant (I := I) 1)
  · simpa using (constant (I := I) 0)

theorem bothVar (i : I) : Both (fun p => p i) :=
  ⟨literal i true, literal i false⟩

theorem bothCompl (hf : Both f) : Both (fun p => 1 - f p) :=
  ⟨hf.2, by simpa using hf.1⟩

theorem bothPow (hf : Both f) (n : ℕ) : Both (fun p => f p ^ n) := by
  induction n with
  | zero => simpa using (bothOne (I := I))
  | succ n ih => simp_rw [pow_succ]; exact bothMul ih hf

omit [Fintype V] in
theorem bothProd (S : Finset V) (F : V → (I → ℝ) → ℝ) (h : ∀ v ∈ S, Both (F v)) :
    Both (fun p => ∏ v ∈ S, F v p) := by
  induction S using Finset.induction_on with
  | empty => simpa using (bothOne (I := I))
  | @insert v s hv ih =>
    simp_rw [prod_insert hv]
    exact bothMul (h v (by simp)) (ih fun u hu => h u (mem_insert_of_mem hu))

omit [Fintype V] in
theorem vsum (S : Finset V) (F : V → (I → ℝ) → ℝ) (h : ∀ v ∈ S, Virtual (F v)) :
    Virtual (fun p => ∑ v ∈ S, F v p) := by
  induction S using Finset.induction_on with
  | empty => simpa using (constant (I := I) 0)
  | @insert v s hv ih =>
    simp_rw [sum_insert hv]
    exact vadd (h v (by simp)) (ih fun u hu => h u (mem_insert_of_mem hu))

theorem common (S : Finset L) (F : L → (I → ℝ) → ℝ) (h : ∀ l, Virtual (F l)) :
    ∃ (A : Type) (_ : Fintype A) (s : A → I), ∀ l ∈ S,
      ∃ n, ∀ p, mass s n p = F l p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Empty, inferInstance, Empty.elim, by simp⟩
  | @insert l a _ ih =>
    obtain ⟨A, _, s, hs⟩ := ih
    obtain ⟨B, _, t, n, hn⟩ := h l
    refine ⟨A ⊕ B, inferInstance, Sum.elim s t, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | ha
    · exact ⟨_, fun p => (padRight s t n p).trans (hn p)⟩
    · obtain ⟨m, hm⟩ := hs j ha
      exact ⟨_, fun p => (padLeft s t m p).trans (hm p)⟩


variable [Fintype I] [Fintype L]

def slots (s : W → I) (i : I) := univ.filter (fun j => s j = i)

def score (s : W → I) (w : W → Bool) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ((slots s i).filter (fun j => w j)).card)

theorem bound (s : W → I) (w : W → Bool) (i : I) :
    score s w i ≤ (slots s i).card := by
  exact card_filter_le _ _

theorem grouped (s : W → I) (w : W → Bool) (p : I → ℝ) :
    prob s p w = weight (fun i => (slots s i).card) (score s w) p := by
  unfold prob weight
  rw [← prod_fiberwise univ s]
  apply prod_congr rfl
  intro i _
  have e : ∏ a ∈ slots s i, bit (p (s a)) (w a) =
      ∏ a ∈ slots s i, bit (p i) (w a) := by
    apply prod_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  change (∏ a ∈ slots s i, bit (p (s a)) (w a)) = p i ^ (score s w i) * (1-p i) ^ ((slots s i).card - score s w i)
  rw [e]
  unfold bit
  rw [prod_ite (fun _ => p i) (fun _ => 1-p i), prod_const, prod_const]
  have eq := card_filter_add_card_filter_not (s := slots s i) (fun a => w a)
  have hs : score s w i = ((slots s i).filter (fun a => w a)).card := rfl
  rw [hs, ← eq, Nat.add_sub_cancel_left]

/-- Integer multiplicities can be compiled by observing an actual vector of bits. -/
theorem realize (s : W → I) (n : L → (W → Bool) → ℕ)
    (h : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → ∑ l, mass s (n l) p = 1) :
    ∃ d : (W → Bool) → L, ∀ (p : I → ℝ) (g : L → ℝ),
      ∑ w, g (d w) * prob s p w = ∑ l, g l * mass s (n l) p := by
  let B := Set.range (score s)
  let e : B → I →₀ ℕ := Subtype.val
  let b : (W → Bool) → B := Set.rangeFactorization (score s)
  let m := fun i => (slots s i).card
  let X := fun j => {w // b w = j}
  let E : (Σ j, X j) ≃ (W → Bool) := Equiv.sigmaFiberEquiv b
  let a : B → L → ℕ := fun j l => ∑ w : X j, n l w.val
  have he : ∀ j i, e j i ≤ m i := by
    rintro ⟨_, w, rfl⟩
    exact bound s w
  have split (p : I → ℝ) (g : (W → Bool) → ℝ) :
      ∑ w, g w * prob s p w = ∑ j, ∑ w : X j, g w.val * weight m (e j) p := by
    rw [← E.sum_comp (fun w => g w * prob s p w), Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro w _
    change g w.val * prob s p w.val = _
    rw [grouped]
    have eq : score s w.val = e j := congrArg e w.property
    rw [eq]
  have masses (p : I → ℝ) (l : L) :
      mass s (n l) p = ∑ j, (a j l : ℝ) * weight m (e j) p := by
    unfold mass
    rw [split p (fun w => (n l w : ℝ))]
    simp [a, sum_mul]
  have bal : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) →
      (∑ l, ∑ j, (a j l : ℝ) * weight m (e j) p) =
        ∑ j, (Fintype.card (X j) : ℝ) * weight m (e j) p := by
    intro p hp
    simp_rw [← masses, h p hp]
    simpa [total] using split p (fun _ => 1)
  obtain ⟨d, hd⟩ := compile m e Subtype.val_injective he X a bal
  refine ⟨fun w => d (E.symm w).1 (E.symm w).2, fun p g => ?_⟩
  simp_rw [masses]
  rw [← hd, ← E.sum_comp (fun w => g (d (E.symm w).1 (E.symm w).2) * prob s p w),
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  rw [E.symm_apply_apply]
  change g (d j w) * prob s p w.val = _
  have eq : score s w.val = e j := congrArg e w.property
  rw [grouped, eq]

theorem table (F : L → (I → ℝ) → ℝ) (h : ∀ l, Virtual (F l))
    (bal : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → (∑ l, F l p) = 1) :
    ∃ (A : Type) (_ : Fintype A) (s : A → I) (d : (A → Bool) → L),
    ∀ (p : I → ℝ) (g : L → ℝ), ∑ w, g (d w) * prob s p w = ∑ l, g l * F l p := by
  obtain ⟨A, _, s, hs⟩ := common univ F h
  choose n hn using fun l => hs l (mem_univ l)
  obtain ⟨d, hd⟩ := realize s n (by simpa only [hn] using bal)
  exact ⟨A, inferInstance, s, d, by simpa only [hn] using hd⟩

end CountWords
