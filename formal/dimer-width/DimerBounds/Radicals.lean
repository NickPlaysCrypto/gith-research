import DimerBounds.Generic

/-! Elementary multiquadratic descent inside the reals.
A square-class independence hypothesis suffices for the separate flips.
The construction uses ordinary subfields, without an automorphism of ℝ. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

def ConjPair (L : Subfield ℝ) (r x y : ℝ) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, x = a + b*r ∧ y = a - b*r

variable {L : Subfield ℝ} {r x y z v : ℝ}

lemma pair_fixed (hx : x ∈ L) : ConjPair L r x x :=
  ⟨x, hx, 0, L.zero_mem, by ring, by ring⟩

lemma pair_radical (L : Subfield ℝ) (r : ℝ) : ConjPair L r r (-r) :=
  ⟨0, L.zero_mem, 1, L.one_mem, by ring, by ring⟩

lemma pair_unique (hr : r ∉ L) (h : ConjPair L r x y) (k : ConjPair L r x z) : y = z := by
  obtain ⟨a,ha,b,hb,h1,rfl⟩ := h
  obtain ⟨c,hc,d,hd,h2,rfl⟩ := k
  have he : b = d := by
    by_contra hne
    have eq : r = (c-a)/(b-d) := (eq_div_iff (sub_ne_zero.mpr hne)).mpr (by nlinarith)
    exact hr (eq.symm ▸ L.div_mem (L.sub_mem hc ha) (L.sub_mem hb hd))
  rw [he] at h1 ⊢
  linarith

lemma pair_add (h : ConjPair L r x y) (k : ConjPair L r z v) :
    ConjPair L r (x+z) (y+v) := by
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl,rfl⟩ := k
  exact ⟨_,L.add_mem ha hc,_,L.add_mem hb hd, by ring, by ring⟩

lemma pair_neg (h : ConjPair L r x y) : ConjPair L r (-x) (-y) := by
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
  exact ⟨_,L.neg_mem ha,_,L.neg_mem hb, by ring, by ring⟩

lemma pair_mul (hs : r^2 ∈ L) (h : ConjPair L r x y) (k : ConjPair L r z v) :
    ConjPair L r (x*z) (y*v) := by
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl,rfl⟩ := k
  exact ⟨_, L.add_mem (L.mul_mem ha hc) (L.mul_mem (L.mul_mem hb hd) hs),
    _, L.add_mem (L.mul_mem ha hd) (L.mul_mem hb hc), by ring, by ring⟩

lemma pair_inv (hs : r^2 ∈ L) (hr : r ∉ L) (h : ConjPair L r x y) :
    ConjPair L r x⁻¹ y⁻¹ := by
  by_cases hx : x = 0
  · subst x
    rw [pair_unique hr h (pair_fixed L.zero_mem), inv_zero]
    exact pair_fixed L.zero_mem
  have hy : y ≠ 0 := by
    intro e
    have hrev : ConjPair L r y x := by
      obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
      exact ⟨a,ha,-b,L.neg_mem hb,by ring,by ring⟩
    subst y
    exact hx (pair_unique hr hrev (pair_fixed L.zero_mem))
  have den : x*y ∈ L := by
    obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
    rw [show (a+b*r)*(a-b*r) = a^2-b^2*r^2 by ring]
    exact L.sub_mem (L.pow_mem ha 2) (L.mul_mem (L.pow_mem hb 2) hs)
  obtain ⟨a,ha,b,hb,hx',hy'⟩ := h
  refine ⟨_, L.div_mem ha den, _, L.div_mem (L.neg_mem hb) den, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

variable {ι : Type} {K : Subfield ℝ} {t : ι → ℝ} {S : Finset ι} {i : ι}

def tower (K : Subfield ℝ) (t : ι → ℝ) (S : Finset ι) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ (t '' (S : Set ι)))

lemma ground (S : Finset ι) (t : ι → ℝ) : K ≤ tower K t S :=
  fun _ hx => Subfield.subset_closure (Or.inl hx)

lemma root_mem (K : Subfield ℝ) (t : ι → ℝ) (hi : i ∈ S) :
    t i ∈ tower K t S :=
  Subfield.subset_closure (Or.inr ⟨i,hi,rfl⟩)

variable [DecidableEq ι]

lemma exists_pair (hSq : t i ^ 2 ∈ K) (hr : t i ∉ tower K t (S.erase i))
    (hx : x ∈ tower K t S) : ∃ y, ConjPair (tower K t (S.erase i)) (t i) x y := by
  let L := tower K t (S.erase i)
  have hs : t i ^ 2 ∈ L := ground _ _ hSq
  induction hx using Subfield.closure_induction with
  | mem x h =>
    rcases h with h | ⟨j,hj,rfl⟩
    · exact ⟨_, pair_fixed (ground _ _ h)⟩
    by_cases e : j = i
    · subst j; exact ⟨_, pair_radical L (t i)⟩
    exact ⟨_, pair_fixed (root_mem K t (mem_erase.mpr ⟨e,hj⟩))⟩
  | one => exact ⟨_, pair_fixed L.one_mem⟩
  | add _ _ _ _ a b => exact ⟨_, pair_add a.choose_spec b.choose_spec⟩
  | mul _ _ _ _ a b => exact ⟨_, pair_mul hs a.choose_spec b.choose_spec⟩
  | neg _ _ a => exact ⟨_, pair_neg a.choose_spec⟩
  | inv _ _ a => exact ⟨_, pair_inv hs hr a.choose_spec⟩

lemma build_flip (hi : i ∈ S) (hsq : t i ^ 2 ∈ K) (hr : t i ∉ tower K t (S.erase i)) :
    ∃ f : tower K t S →+* ℝ, (∀ x : tower K t S, (x : ℝ) ∈ tower K t (S.erase i) → f x = x) ∧
      f ⟨t i, root_mem K t hi⟩ = -(t i) := by
  choose f hf using fun x : tower K t S => exists_pair hsq hr x.property
  have hs : t i ^ 2 ∈ tower K t (S.erase i) := ground _ _ hsq
  let F : tower K t S →+* ℝ := {
    toFun := f
    map_zero' := pair_unique hr (hf 0) (pair_fixed (Subfield.zero_mem _))
    map_one' := pair_unique hr (hf 1) (pair_fixed (Subfield.one_mem _))
    map_add' := fun x y => pair_unique hr (hf (x+y)) (pair_add (hf x) (hf y))
    map_mul' := fun x y => pair_unique hr (hf (x*y)) (pair_mul hs (hf x) (hf y)) }
  exact ⟨F, fun x h => pair_unique hr (hf x) (pair_fixed h),
    pair_unique hr (hf ⟨t i, root_mem K t hi⟩) (pair_radical _ _)⟩


/-- If a square descends, its root descends after multiplication by a subproduct. -/
theorem square_descent (hsq : ∀ j, t j ^ 2 ∈ K)
    (hx : x ∈ tower K t S) (hg : x^2 ∈ K) :
    ∃ U ⊆ S, x * (∏ j ∈ U, t j) ∈ K := by
  induction S using Finset.strongInductionOn generalizing x
  · rename_i S ih
    rcases S.eq_empty_or_nonempty with h0 | hn
    · subst S
      have le : tower K t ∅ ≤ K := Subfield.closure_le.mpr (by simp)
      exact ⟨∅, Subset.refl _, by simpa using le hx⟩
    obtain ⟨i,hi⟩ := hn
    let L := tower K t (S.erase i)
    have prev : x ∈ L → ∃ U ⊆ S, x * (∏ j ∈ U, t j) ∈ K := by
      intro hh
      obtain ⟨U,hU,hu⟩ := ih (S.erase i) (erase_ssubset hi) hh hg
      exact ⟨U, hU.trans (erase_subset _ _), hu⟩
    by_cases hr : t i ∈ L
    · have le : tower K t S ≤ L := by
        apply Subfield.closure_le.mpr
        intro y hy
        rcases hy with hy | ⟨j,hj,rfl⟩
        · exact ground _ _ hy
        by_cases e : j = i
        · rwa [e]
        exact root_mem K t (mem_erase.mpr ⟨e,hj⟩)
      exact prev (le hx)
    obtain ⟨y,hy⟩ := exists_pair (hsq i) hr hx
    have hs : t i ^ 2 ∈ L := ground _ _ (hsq i)
    have hh : x * x ∈ L := ground _ _ (by rwa [← pow_two])
    have he : y^2 = x^2 := by
      rw [pow_two, pow_two]
      exact pair_unique hr (pair_mul hs hy hy) (pair_fixed hh)
    obtain ⟨a,ha,b,hb,h1,h2⟩ := hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · have eq : x = a := by linarith
      exact prev (eq.symm ▸ ha)
    have hx' : x * t i ∈ L := by
      rw [show x = b * t i by linarith, mul_assoc, ← pow_two]
      exact L.mul_mem hb hs
    have hg' : (x*t i)^2 ∈ K := by
      rw [mul_pow]
      exact K.mul_mem hg (hsq i)
    obtain ⟨U,hU,hu⟩ := ih (S.erase i) (erase_ssubset hi) hx' hg'
    have ni : i ∉ U := fun h => notMem_erase i S (hU h)
    refine ⟨insert i U, insert_subset hi (hU.trans (erase_subset _ _)), ?_⟩
    rwa [prod_insert ni, ← mul_assoc]

/-- A checkable arithmetic criterion over the cosine field. -/
def IndependentSquares (K : Subfield ℝ) (t : ι → ℝ) : Prop :=
  ∀ U : Finset ι, U.Nonempty → ∀ b ∈ K, b^2 ≠ ∏ j ∈ U, t j ^ 2

lemma radical_outside (hsq : ∀ j, t j ^ 2 ∈ K) (h : IndependentSquares K t)
    (S : Finset ι) (i : ι) : t i ∉ tower K t (S.erase i) := by
  intro hi
  obtain ⟨U,hU,hu⟩ := square_descent hsq hi (hsq i)
  have ni : i ∉ U := fun h => notMem_erase i S (hU h)
  apply h (insert i U) (insert_nonempty _ _) _ hu
  rw [prod_insert ni, prod_pow, mul_pow]

def cosineField (w : ℕ) : Subfield ℝ := Subfield.closure (Set.range (cosine w))

theorem flips_of_square_classes {w : ℕ}
    (h : IndependentSquares (cosineField w) (radical w)) : RadicalFlips w := by
  let K := cosineField w
  have hc (i) : cosine w i ∈ K := Subfield.subset_closure (Set.mem_range_self i)
  have hs (i) : radical w i ^ 2 ∈ K := by
    rw [radical, Real.sq_sqrt (by positivity)]
    exact K.add_mem K.one_mem (K.pow_mem (hc _) _)
  let E := tower K (radical w) univ
  let c (i) : E := ⟨cosine w i, ground _ _ (hc i)⟩
  let t (i) : E := ⟨radical w i, root_mem K _ (mem_univ i)⟩
  refine ⟨E, c, t, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
  obtain ⟨f,hf,neg⟩ := build_flip (mem_univ i) (hs i) (radical_outside hs h univ i)
  exact ⟨f, fun j => hf (c j) (ground _ _ (hc j)), neg,
    fun j hj => hf (t j) (root_mem K _ (mem_erase.mpr ⟨hj,mem_univ _⟩))⟩

theorem generic_of_square_classes {w : ℕ} (st : StanleyEven w)
    (h : IndependentSquares (cosineField w) (radical w)) : GenericBound w (3^(w/2)) :=
  generic_exponential st (flips_of_square_classes h)

end DimerStrip
