import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Support
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases

-- Mixed
/-!
A finite sum of functions on a product, each insensitive to at least
one coordinate, cannot have a missing slice in every direction unless
it vanishes. Differencing in one insensitive coordinate eliminates a
summand while leaving the sum unchanged. The coordinates may have
different types. No Fourier expansion or field structure is required.
-/
namespace PhysicsLab.EMGeometry.Mixed

variable {ι κ A : Type*} {X : ι → Type*} [AddCommGroup A]

def misses (f : (∀ i, X i) → A) (i : ι) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

theorem mixed_zero (s : Finset κ) (f : κ → (∀ i, X i) → A) (F : (∀ i, X i) → A)
    (he : ∀ x, F x = ∑ a ∈ s, f a x)
    (hm : ∀ a ∈ s, ∃ i, misses (f a) i)
    (hz : ∀ i, ∃ v : X i, ∀ x, x i = v → F x = 0) :
    F = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    funext x
    rw [he, Finset.sum_empty]
    rfl
  | @insert a s ha ih =>
    obtain ⟨i, hi⟩ := hm a (Finset.mem_insert_self _ _)
    obtain ⟨v, hv⟩ := hz i
    let π (x : ∀ i, X i) := Function.update x i v
    have hπ (x : ∀ i, X i) : F (π x) = 0 := hv _ (Function.update_self _ _ _)
    have hkill (x : ∀ i, X i) : f a x = f a (π x) :=
      hi x _ (fun j hj => (Function.update_of_ne hj _ _).symm)
    apply ih (fun b x => f b x - f b (π x))
    · intro x
      rw [Finset.sum_sub_distrib]
      calc
        F x = F x - F (π x) := by rw [hπ, sub_zero]
        _ = _ := by
          rw [he x, he (π x), Finset.sum_insert ha, Finset.sum_insert ha, hkill x,
            add_sub_add_left_eq_sub]
    · intro b hb
      obtain ⟨j, hj⟩ := hm b (Finset.mem_insert_of_mem hb)
      refine ⟨j, fun x y heq => congrArg₂ (· - ·) (hj x y heq) (hj _ _ ?_)⟩
      intro k hk
      by_cases hki : k = i
      · subst k
        simp [π]
      · simp only [π, Function.update_of_ne hki, heq k hk]

theorem sparse_zero (s : Finset κ) (f : κ → (∀ i, X i) → A) (F : (∀ i, X i) → A)
    (he : ∀ x, F x = ∑ a ∈ s, f a x)
    (hm : ∀ a ∈ s, ∃ i, misses (f a) i)
    (hfin : (Function.support F).Finite)
    (hsmall : ∀ i, (Function.support F).ncard < Nat.card (X i)) :
    F = 0 := by
  apply mixed_zero s f F he hm
  intro i
  by_contra! hn
  have hsurj : Function.Surjective (fun x : Function.support F => x.val i) := by
    intro v
    obtain ⟨x,hx,hne⟩ := hn v
    exact ⟨⟨x,hne⟩,hx⟩
  let _ : Finite (Function.support F) := hfin.to_subtype
  exact (hsmall i).not_ge (Nat.card_le_card_of_surjective _ hsurj)

end PhysicsLab.EMGeometry.Mixed

-- Projection
/-! Abstract core of the sparse CRT argument. A component constant across
all the omitted coordinates has small support. Applying a list of translated
differences leaves that component below the mixed-difference bound. -/
namespace PhysicsLab.EMGeometry.Projection
open scoped Classical
open Function
noncomputable section

variable {S T Y A : Type} [AddCommGroup A]

theorem copies [Finite T] [Finite Y] [Finite S] (W : (S × T × Y) → A) (F : Y → A)
    (h : ∀ y, F y ≠ 0 → ∀ t : T, ∃ s : S, W (s,t,y) ≠ 0) :
    Nat.card T * (support F).ncard ≤ (support W).ncard := by
  have hs (u : T × support F) : ∃ s, W (s,u.1,u.2.val) ≠ 0 := h _ u.2.property u.1
  choose f hf using hs
  let i : T × support F → support W := fun u => ⟨(f u,u.1,u.2.val),hf u⟩
  have hi : Injective i := by
    intro u v huv
    have he := congrArg Subtype.val huv
    exact Prod.ext (congrArg (fun z => z.2.1) he)
      (Subtype.ext (congrArg (fun z => z.2.2) he))
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective i hi

theorem partial_sum [Finite T] [Finite Y] [Fintype S] (W : (S × T × Y) → A) (F : Y → A)
    (L : S → A →+ A) (h : ∀ t y, F y = ∑ s : S, L s (W (s,t,y))) :
    Nat.card T * (support F).ncard ≤ (support W).ncard := by
  apply copies
  intro y hy t
  by_contra! he
  apply hy
  rw [h t]
  simp [he]

def diff (d : (Y ≃ Y) × (A →+ A)) (F : Y → A) : Y → A :=
  fun y => F y - d.2 (F (d.1 y))

def chain (D : List ((Y ≃ Y) × (A →+ A))) (F : Y → A) : Y → A :=
  D.foldr diff F

theorem diff_bound [Finite Y] (d : (Y ≃ Y) × (A →+ A)) (F : Y → A) :
    (support (diff d F)).ncard ≤ 2 * (support F).ncard := by
  have hsub : support (diff d F) ⊆ support F ∪ d.1.symm '' support F := by
    intro y hy
    by_cases h : F y = 0
    · refine Or.inr ⟨d.1 y,?_,d.1.symm_apply_apply y⟩
      intro hz
      exact hy (by simp [diff,h,show F (d.1 y) = 0 from hz])
    · exact Or.inl h
  rw [two_mul]
  exact (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le) _))

theorem chain_bound [Finite Y] (D : List ((Y ≃ Y) × (A →+ A))) (F : Y → A) :
    (support (chain D F)).ncard ≤ 2^D.length * (support F).ncard := by
  induction D with
  | nil => simp [chain]
  | cons a D ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (diff_bound a (chain D F)).trans (Nat.mul_le_mul_left _ ih)

theorem sparse_projection {ι κ : Type} {X : ι → Type} [Finite (∀ i, X i)]
    [Finite T] [Fintype S] (W : (S × T × (∀ i, X i)) → A) (F : (∀ i, X i) → A)
    (L : S → A →+ A) (h : ∀ t y, F y = ∑ s : S, L s (W (s,t,y)))
    (D : List (((∀ i, X i) ≃ (∀ i, X i)) × (A →+ A))) (b : ℕ)
    (hb : 2^D.length ≤ b * Nat.card T)
    (hs : ∀ i, b * (support W).ncard < Nat.card (X i))
    (s : Finset κ) (f : κ → (∀ i, X i) → A)
    (he : ∀ x, chain D F x = ∑ a ∈ s, f a x)
    (hm : ∀ a ∈ s, ∃ i, Mixed.misses (f a) i) : chain D F = 0 := by
  apply Mixed.sparse_zero s f _ he hm (Set.toFinite _)
  intro i
  have hl := (chain_bound D F).trans (Nat.mul_le_mul_right _ hb)
  rw [mul_assoc] at hl
  exact (hl.trans (Nat.mul_le_mul_left b (partial_sum W F L h))).trans_lt (hs i)

end
end PhysicsLab.EMGeometry.Projection

-- Uncertainty
/-!
Support uncertainty for an arbitrary finite abelian group. Use Additive
to express a multiplicative group such as the units of a residue ring.
The transform here is unnormalized. Inversion follows from the character
sum over the dual group, and two triangle inequalities suffice.
-/
namespace PhysicsLab.EMGeometry.Uncertainty
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def transform (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * χ (-x)

theorem inversion (f : G → ℂ) (y : G) :
    ∑ χ : AddChar G ℂ, transform f χ * χ y = (Fintype.card G : ℂ) * f y := by
  classical
  simp only [transform, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  rw [Fintype.sum_eq_single y]
  · simp [mul_comm]
  · intro x hx
    have hn : -x + y ≠ 0 := by simpa [neg_add_eq_zero] using hx
    rw [if_neg hn, mul_zero]

theorem norm_transform_le (f : G → ℂ) (χ : AddChar G ℂ) :
    ‖transform f χ‖ ≤ ∑ x, ‖f x‖ := by
  unfold transform
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem sum_support_bound {X : Type*} [Fintype X] (f : X → ℂ) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C) :
    (∑ x, ‖f x‖) ≤ ((Function.support f).ncard : ℝ) * C := by
  classical
  let s := (Set.toFinite (Function.support f)).toFinset
  have he : ∑ x ∈ s, ‖f x‖ = ∑ x, ‖f x‖ := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hz : f x = 0 := by simpa [s, Function.mem_support] using hx
    rw [hz, norm_zero]
  rw [← he, Set.ncard_eq_toFinset_card]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s (fun x => ‖f x‖) C
    (fun x _ => h x)

theorem norm_inversion_le (f : G → ℂ) (y : G) :
    (Fintype.card G : ℝ) * ‖f y‖ ≤ ∑ χ : AddChar G ℂ, ‖transform f χ‖ := by
  rw [← Complex.norm_natCast, ← norm_mul, ← inversion]
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem support_product (f : G → ℂ) (hf : f ≠ 0) :
    Fintype.card G ≤ (Function.support f).ncard * (Function.support (transform f)).ncard := by
  have hpos : 0 < ∑ x, ‖f x‖ := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨x, Finset.mem_univ _, norm_pos_iff.mpr hx⟩
  have h1 := sum_support_bound (transform f) _ (norm_transform_le f)
  have h2 (y : G) := (norm_inversion_le f y).trans h1
  let C := ((Function.support (transform f)).ncard : ℝ) * ∑ x, ‖f x‖
  have h3 : ∀ y, ‖f y‖ ≤ C / (Fintype.card G : ℝ) := by
    intro y
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h2 y
  have h4 := sum_support_bound f _ h3
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm] at h4
  dsimp only [C] at h4
  rw [← mul_assoc] at h4
  exact_mod_cast (le_of_mul_le_mul_right h4 hpos)

end
end PhysicsLab.EMGeometry.Uncertainty

-- Slices
/-! A transform supported on a few evaluation slices forces a small order
in at least one direction. The input group uses additive notation. -/
namespace PhysicsLab.EMGeometry.Slices
open Uncertainty Function
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G]

def fiber (x : G) (c : ℂ) := Finset.univ.filter fun χ : AddChar G ℂ => χ x = c

omit [Fintype G] in
theorem direction_sum (x : G) (χ : AddChar G ℂ) :
    ∑ j ∈ Finset.range (addOrderOf x), χ (j • x) =
      if χ x = 1 then (addOrderOf x : ℂ) else 0 := by
  simp only [AddChar.map_nsmul_eq_pow]
  split_ifs with h
  · simp [h]
  · apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
    rw [geom_sum_mul, ← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero]
    simp

theorem fiber_one (x : G) : (fiber x 1).card * addOrderOf x = Fintype.card G := by
  have h : ∑ χ : AddChar G ℂ, ∑ j ∈ Finset.range (addOrderOf x), χ (j • x) =
      (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm]
    simp only [AddChar.sum_apply_eq_ite]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (addOrderOf_pos x))]
    · simp
    · intro j hj hn
      rw [if_neg]
      exact fun he => (Finset.mem_range.mp hj).not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (addOrderOf_dvd_of_nsmul_eq_zero he))
  simp only [direction_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  unfold fiber
  exact_mod_cast h

theorem fiber_bound (x : G) (c : ℂ) :
    (fiber x c).card * addOrderOf x ≤ Fintype.card G := by
  by_cases h : (fiber x c).Nonempty
  · obtain ⟨ψ,hψ⟩ := h
    have hψ' := (Finset.mem_filter.mp hψ).2
    rw [← fiber_one x]
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card_of_injOn (fun χ => χ - ψ)
    · intro χ hχ
      have he := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [AddChar.sub_apply,he,← hψ',← AddChar.map_add_eq_mul]
      simp
    · exact fun _ _ _ _ he => sub_left_injective he
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem small_order {ι : Type} (s : Finset ι) (x : ι → G) (c : ι → ℂ)
    (f : G → ℂ) (hf : f ≠ 0)
    (h : ∀ χ, transform f χ ≠ 0 → ∃ i ∈ s, χ (x i) = c i) :
    ∃ i ∈ s, addOrderOf (x i) ≤ s.card * (support f).ncard := by
  let u := s.biUnion (fun i => fiber (x i) (c i))
  have hu : (support (transform f)).ncard ≤ u.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro χ hχ
    obtain ⟨i,hi,he⟩ := h χ hχ
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have hl := (support_product f hf).trans ((Nat.mul_le_mul_left _ hu).trans
    (Nat.mul_le_mul_left _ (Finset.card_biUnion_le)))
  have hs : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,Nat.mul_zero] at hl
    exact (Fintype.card_pos (α := G)).not_ge hl
  by_contra! hn
  have hh : ∀ i ∈ s, (fiber (x i) (c i)).card * (s.card * (support f).ncard) < Fintype.card G := by
    intro i hi
    by_cases hu' : (fiber (x i) (c i)).card = 0
    · simpa [hu'] using (Fintype.card_pos (α := G))
    exact (Nat.mul_lt_mul_of_pos_left (hn i hi) (Nat.pos_of_ne_zero hu')).trans_le (fiber_bound _ _)
  have hk := Finset.sum_lt_sum_of_nonempty hs hh
  rw [← Finset.sum_mul,Finset.sum_const,smul_eq_mul] at hk
  exact hk.not_ge (by rw [Nat.mul_comm _ (s.card * _), Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hl)

end
end PhysicsLab.EMGeometry.Slices

-- Reduction
/-! Small-order reduction after projecting onto small CRT factors. The
remaining Fourier exclusion is expressed as a missing-coordinate expansion.
The omitted factors determine the direction list D. -/
namespace PhysicsLab.EMGeometry.Reduction
open Uncertainty Projection Slices Function
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def step (p : G × ℂ) : (G ≃ G) × (ℂ →+ ℂ) :=
  (Equiv.addRight p.1, AddMonoidHom.mulLeft p.2)

theorem translate (x : G) (F : G → ℂ) (χ : AddChar G ℂ) :
    transform (fun y => F (y+x)) χ = transform F χ * χ x := by
  unfold transform
  rw [Finset.sum_mul,← Equiv.sum_comp (Equiv.addRight x) (fun y => F y * χ (-y) * χ x)]
  apply Finset.sum_congr rfl
  intro y _
  change F (y+x) * χ (-y) = F (y+x) * χ (-(y+x)) * χ x
  rw [mul_assoc,← AddChar.map_add_eq_mul,show -(y+x)+x = -y by abel]

theorem symbol (p : G × ℂ) (F : G → ℂ) (χ : AddChar G ℂ) :
    transform (diff (step p) F) χ = (1-p.2*χ p.1) * transform F χ := by
  have he : transform (diff (step p) F) χ =
      transform F χ - p.2 * transform (fun y => F (y+p.1)) χ := by
    unfold transform
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    change (F y-p.2*F (y+p.1))*χ (-y) = _
    ring
  rw [he,translate]
  ring

theorem slice_cover (D : List (G × ℂ)) (F : G → ℂ) (χ : AddChar G ℂ)
    (h : transform (chain (D.map step) F) χ = 0) (hne : transform F χ ≠ 0) :
    ∃ p ∈ D.toFinset, χ p.1 = p.2⁻¹ := by
  induction D with
  | nil => exact False.elim (hne h)
  | cons p D ih =>
    change transform (diff (step p) (chain (D.map step) F)) χ = 0 at h
    rw [symbol] at h
    rcases mul_eq_zero.mp h with hz|ht
    · exact ⟨p,by simp,eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hz).symm⟩
    · obtain ⟨q,hq,hχ⟩ := ih ht
      exact ⟨q,by simp [hq],hχ⟩

theorem order_bound (D : List (G × ℂ)) (F : G → ℂ) (hf : F ≠ 0)
    (h : chain (D.map step) F = 0) :
    ∃ p ∈ D, addOrderOf p.1 ≤ D.length * (support F).ncard := by
  have hu (χ : AddChar G ℂ) : transform (chain (D.map step) F) χ = 0 := by
    rw [h]; simp [transform]
  obtain ⟨p,hp,ha⟩ := small_order D.toFinset Prod.fst (fun p => p.2⁻¹) F hf
    (fun χ => slice_cover D F χ (hu χ))
  exact ⟨p,List.mem_toFinset.mp hp,ha.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))⟩

theorem finite_reduction {S T ι κ : Type} {X : ι → Type} [∀ i, AddCommGroup (X i)]
    [Fintype (∀ i, X i)] [Finite T] [Fintype S] (ht : 0 < Nat.card T)
    (W : (S × T × (∀ i, X i)) → ℂ) (F : (∀ i, X i) → ℂ) (hf : F ≠ 0)
    (L : S → ℂ →+ ℂ) (h : ∀ t y, F y = ∑ s : S, L s (W (s,t,y)))
    (D : List ((∀ i, X i) × ℂ)) (b : ℕ)
    (hb : 2^D.length ≤ b * Nat.card T)
    (hs : ∀ i, b * (support W).ncard < Nat.card (X i))
    (s : Finset κ) (f : κ → (∀ i, X i) → ℂ)
    (he : ∀ x, chain (D.map step) F x = ∑ a ∈ s, f a x)
    (hm : ∀ a ∈ s, ∃ i, Mixed.misses (f a) i) :
    ∃ p ∈ D, addOrderOf p.1 ≤ D.length * ((support W).ncard / Nat.card T) := by
  have hz := sparse_projection W F L h (D.map step) b (by simpa using hb) hs s f he hm
  obtain ⟨p,hp,ho⟩ := order_bound D F hf hz
  have hc := partial_sum W F L h
  rw [Nat.mul_comm] at hc
  exact ⟨p,hp,ho.trans (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le ht).mpr hc))⟩

end
end PhysicsLab.EMGeometry.Reduction

-- Maximal
/-! Select a character with the fewest trivial coordinates and push the
twisted measure down to precisely those coordinates. Every nonzero twist
on the quotient would improve the chosen character. Thus each nonzero
coefficient needs a support point over every point of the quotient. -/
namespace PhysicsLab.EMGeometry.Maximal
open Uncertainty Function
open scoped Classical
noncomputable section

variable {G Y T : Type} [AddCommGroup G] [Fintype G] [AddCommGroup T] [Fintype T]

def partialCoeff (W : G × Y → ℂ) (χ : AddChar G ℂ) (y : Y) : ℂ :=
  transform (fun x => W (x,y)) χ

theorem detects (f : G → ℂ) (hf : f ≠ 0) : ∃ χ, transform f χ ≠ 0 := by
  by_contra! h
  apply hf
  funext x
  have he := inversion f x
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [h,hc] using he.symm

theorem exists_partial (W : G × Y → ℂ) (hw : W ≠ 0) : ∃ χ, partialCoeff W χ ≠ 0 := by
  obtain ⟨⟨x,y⟩,hx⟩ := Function.ne_iff.mp hw
  obtain ⟨χ,hχ⟩ := detects (fun z => W (z,y)) (Function.ne_iff.mpr ⟨x,hx⟩)
  exact ⟨χ,Function.ne_iff.mpr ⟨y,hχ⟩⟩

def push (π : G →+ T) (f : G → ℂ) (χ : AddChar G ℂ) (t : T) : ℂ :=
  ∑ x, if π x = t then f x * χ (-x) else 0

theorem push_transform (π : G →+ T) (f : G → ℂ) (χ : AddChar G ℂ) (η : AddChar T ℂ) :
    transform (push π f χ) η = transform f (χ + η.compAddMonoidHom π) := by
  simp only [transform,push,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem push_uniform (π : G →+ T) (f : G → ℂ) (χ : AddChar G ℂ)
    (h : ∀ η : AddChar T ℂ, η ≠ 0 → transform f (χ + η.compAddMonoidHom π) = 0)
    (t : T) : (Fintype.card T : ℂ) * push π f χ t = transform f χ := by
  rw [← inversion, Fintype.sum_eq_single 0]
  · rw [push_transform]
    have hz : (0 : AddChar T ℂ).compAddMonoidHom π = 0 := AddChar.ext _ _ fun _ => rfl
    simp [hz]
  · intro η hη
    rw [push_transform,h η hη,zero_mul]

theorem fibers [Finite Y] (W : G × Y → ℂ) (χ : AddChar G ℂ) (π : G →+ T)
    (h : ∀ η : AddChar T ℂ, η ≠ 0 → partialCoeff W (χ + η.compAddMonoidHom π) = 0) :
    Nat.card T * (support (partialCoeff W χ)).ncard ≤ (support W).ncard := by
  have hs (z : T × support (partialCoeff W χ)) : ∃ x, π x = z.1 ∧ W (x,z.2.val) ≠ 0 := by
    by_contra! hn
    apply z.2.property
    unfold partialCoeff
    rw [← push_uniform π _ _ (fun η hη => congrFun (h η hη) z.2.val) z.1]
    apply mul_eq_zero_of_right
    unfold push
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · simp [hn x hx]
    · rfl
  choose x hx using hs
  let i : T × support (partialCoeff W χ) → support W := fun z => ⟨(x z,z.2.val),(hx z).2⟩
  have hi : Injective i := by
    intro z w he
    have e := congrArg Subtype.val he
    exact Prod.ext ((hx z).1.symm.trans ((congrArg (fun v => π v.1) e).trans (hx w).1))
      (Subtype.ext (congrArg Prod.snd e))
  simpa only [Nat.card_prod,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective i hi

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]

def omitted (χ : AddChar (∀ i, X i) ℂ) : Finset ι :=
  Finset.univ.filter fun i => ∀ x : X i, χ (Pi.single i x) = 1

def restrict (s : Finset ι) : (∀ i, X i) →+ (∀ i : s, X i.val) where
  toFun x i := x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twist (χ : AddChar (∀ i, X i) ℂ) (η : AddChar (∀ i : omitted χ, X i.val) ℂ)
    (hη : η ≠ 0) :
    omitted (χ + η.compAddMonoidHom (restrict (omitted χ))) ⊂ omitted χ := by
  have hs : omitted (χ + η.compAddMonoidHom (restrict (omitted χ))) ⊆ omitted χ := by
    intro i hi
    by_contra hn
    apply hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x => ?_⟩
    have hz : (restrict (omitted χ)) (Pi.single i x) = 0 := by
      funext j
      exact Pi.single_eq_of_ne (show j.val ≠ i from fun he => hn (he ▸ j.property)) x
    have hh := (Finset.mem_filter.mp hi).2 x
    simpa [hz] using hh
  refine ⟨hs,fun h => hη ?_⟩
  have hu (j : omitted χ) (x : X j.val) : η (Pi.single j x) = 1 := by
    have he : (restrict (omitted χ)) (Pi.single j.val x) = Pi.single j x := by
      funext k
      change Pi.single j.val x k.val = _
      by_cases hk : k = j
      · subst k
        simp
      rw [Pi.single_eq_of_ne (show k.val ≠ j.val by exact fun e => hk (Subtype.ext e)),
        Pi.single_eq_of_ne hk]
    have hh := (Finset.mem_filter.mp (h j.property)).2 x
    simpa only [AddChar.add_apply,AddChar.compAddMonoidHom_apply,he,
      (Finset.mem_filter.mp j.property).2 x,one_mul] using hh
  apply AddChar.ext
  intro z
  rw [AddChar.zero_apply,← Finset.univ_sum_single z]
  generalize (Finset.univ : Finset ↥(omitted χ)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha,AddChar.map_add_eq_mul,hu,ih,one_mul]

theorem select [Finite Y] (W : (∀ i, X i) × Y → ℂ) (hw : W ≠ 0) :
    ∃ χ, partialCoeff W χ ≠ 0 ∧
      Nat.card (∀ i : omitted χ, X i.val) * (support (partialCoeff W χ)).ncard ≤
        (support W).ncard := by
  let s := Finset.univ.filter fun χ => partialCoeff W χ ≠ 0
  obtain ⟨φ,hφ⟩ := exists_partial W hw
  obtain ⟨χ,hχ,hm⟩ := Finset.exists_min_image s (fun χ => (omitted χ).card)
    ⟨φ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hφ⟩⟩
  refine ⟨χ,(Finset.mem_filter.mp hχ).2,fibers W χ (restrict (omitted χ)) ?_⟩
  intro η hη
  by_contra h
  exact (Finset.card_lt_card (twist χ η hη)).not_ge
    (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end
end PhysicsLab.EMGeometry.Maximal

-- SparseOrder
/-! Turn a character exclusion into a small-order direction. The hypothesis
on each nonzero Fourier coefficient is a union of two alternatives. A
direction attached to an omitted small coordinate kills the coefficient,
or the large character ignores a coordinate. Neither a partial sum nor a
missing-coordinate expansion is assumed. -/
namespace PhysicsLab.EMGeometry.SparseOrder
open Uncertainty Projection Reduction PhysicsLab.EMGeometry.Maximal Function
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem survives (D : List (G × ℂ)) (F : G → ℂ) (ψ : AddChar G ℂ)
    (h : transform (chain (D.map step) F) ψ ≠ 0) :
    transform F ψ ≠ 0 ∧ ∀ p ∈ D, p.2 * ψ p.1 ≠ 1 := by
  induction D with
  | nil => exact ⟨h,by simp⟩
  | cons p D ih =>
    change transform (diff (step p) (chain (D.map step) F)) ψ ≠ 0 at h
    rw [symbol] at h
    have hh := ih (right_ne_zero_of_mul h)
    refine ⟨hh.1,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fun he => left_ne_zero_of_mul h (sub_eq_zero.mpr he.symm)
    · exact hh.2 a ha

variable {κ : Type} {Y : κ → Type} [∀ j, AddCommGroup (Y j)] [Fintype (∀ j, Y j)]

theorem vanishes (f : (∀ j, Y j) → ℂ)
    (hs : ∀ j, (support f).ncard < Nat.card (Y j))
    (hm : ∀ ψ, transform f ψ ≠ 0 → ∃ j, Mixed.misses ψ j) :
    f = 0 := by
  let s := Finset.univ.filter fun ψ => transform f ψ ≠ 0
  let g := fun (ψ : AddChar (∀ j, Y j) ℂ) y =>
    (transform f ψ * ψ y) / (Fintype.card (∀ j, Y j) : ℂ)
  refine Mixed.sparse_zero s g f ?_ ?_ (Set.toFinite _) hs
  · intro x
    unfold s g
    rw [← Finset.sum_div,Finset.sum_filter_of_ne, inversion, mul_div_cancel_left₀]
    · exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    · intro ψ _ hn
      exact left_ne_zero_of_mul hn
  · intro ψ hψ
    obtain ⟨j,hj⟩ := hm ψ (Finset.mem_filter.mp hψ).2
    refine ⟨j,fun x y h => ?_⟩
    unfold g
    rw [hj _ _ h]

theorem sparse_direction (D : List ((∀ j, Y j) × ℂ)) (F : (∀ j, Y j) → ℂ)
    (hf : F ≠ 0) (hs : ∀ j, 2^D.length * (support F).ncard < Nat.card (Y j))
    (hm : ∀ ψ, transform F ψ ≠ 0 →
      (∃ p ∈ D, p.2 * ψ p.1 = 1) ∨ ∃ j, Mixed.misses ψ j) :
    ∃ p ∈ D, addOrderOf p.1 ≤ D.length * (support F).ncard := by
  apply order_bound D F hf
  apply vanishes
  · intro j
    exact (chain_bound (D.map step) F).trans_lt (by simpa using hs j)
  · intro ψ hψ
    obtain ⟨h,hkill⟩ := survives D F ψ hψ
    exact (hm ψ h).resolve_left fun ⟨p,hp,he⟩ => hkill p hp he

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]

def excluded (W : (∀ i, X i) × (∀ j, Y j) → ℂ) (a : ι → ∀ i, X i) (d : ι → ∀ j, Y j) : Prop :=
  ∀ χ ψ, transform (partialCoeff W χ) ψ ≠ 0 →
    (∃ i ∈ omitted χ, χ (a i) * ψ (d i) = 1) ∨ ∃ j, Mixed.misses ψ j

theorem small_order (W : (∀ i, X i) × (∀ j, Y j) → ℂ) (hw : W ≠ 0)
    (a : ι → ∀ i, X i) (d : ι → ∀ j, Y j) (he : excluded W a d)
    (b : ℕ) (hb : ∀ s : Finset ι, 2^s.card ≤ b * Nat.card (∀ i : s, X i.val))
    (hs : ∀ j, b * (support W).ncard < Nat.card (Y j)) :
    ∃ χ, partialCoeff W χ ≠ 0 ∧ ∃ i ∈ omitted χ,
      addOrderOf (d i) ≤ (omitted χ).card * ((support W).ncard / Nat.card (∀ z : omitted χ, X z.val)) := by
  obtain ⟨χ,hχ,hc⟩ := select W hw
  let D := (omitted χ).toList.map (fun i => (d i,χ (a i)))
  have hl : D.length = (omitted χ).card := by simp [D]
  have hsize (j : κ) : 2^D.length * (support (partialCoeff W χ)).ncard < Nat.card (Y j) := by
    rw [hl]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (hb (omitted χ)))
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left b hc).trans_lt (hs j)
  have hex (ψ : AddChar (∀ j, Y j) ℂ) (hψ : transform (partialCoeff W χ) ψ ≠ 0) :
      (∃ p ∈ D, p.2 * ψ p.1 = 1) ∨ ∃ j, Mixed.misses ψ j := by
    refine (he χ ψ hψ).imp_left ?_
    rintro ⟨i,hi,h⟩
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,h⟩
  obtain ⟨p,hp,ho⟩ := sparse_direction D (partialCoeff W χ) hχ hsize hex
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  rw [hl] at ho
  exact ⟨χ,hχ,i,Finset.mem_toList.mp hi,ho.trans (Nat.mul_le_mul_left _
    ((Nat.le_div_iff_mul_le Nat.card_pos).mpr (by rw [Nat.mul_comm]; exact hc)))⟩

end
end PhysicsLab.EMGeometry.SparseOrder

-- Abel
/-! Summation by parts for periodic Dirichlet series on the right half-plane.
The first differences have zero mean, so the apparent pole is removable.
Work with differences of adjacent powers rather than a conditionally
convergent Fourier series at the boundary. -/
namespace PhysicsLab.EMGeometry.Abel
open Complex Filter Topology Set
noncomputable section

variable {N : ℕ} [NeZero N]

def delta (A : ZMod N → ℂ) (x : ZMod N) : ℂ := A x - A (x-1)

theorem delta_sum (A : ZMod N → ℂ) : ∑ j, delta A j = 0 := by
  unfold delta
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight 1) A).symm

def diffPower (n : ℕ) (s : ℂ) : ℂ :=
  ((n:ℂ)+1) ^ (-s) - ((n:ℂ)+1+1) ^ (-s)

theorem bound {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖diffPower n s‖ ≤ ‖s‖ * ((n:ℝ)+1) ^ (-s.re-1) := by
  have ha : 0 < (n:ℝ)+1 := by positivity
  have hn : -s ≠ 0 := neg_ne_zero.mpr fun h => by simp [h] at hs
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ => (x:ℂ) ^ (-s)) (f' := fun x => -s * (x:ℂ) ^ (-s-1))
    (a := (n:ℝ)+1) (b := (n:ℝ)+1+1) (C := ‖s‖ * ((n:ℝ)+1) ^ (-s.re-1))
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hn).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1),sub_re,neg_re,one_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg _))
    _ (right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev] at hb
  simpa [diffPower] using hb

def term (A : ZMod N → ℂ) (n : ℕ) (s : ℂ) := A (n+1) * diffPower n s

theorem majorant (A : ZMod N → ℂ) {a R : ℝ} (ha : 0 < a) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n s, a < s.re → ‖s‖ < R → ‖term A n s‖ ≤ u n := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x => ‖A x‖)).bddAbove
  have hc : ∀ x, ‖A x‖ ≤ C := fun x => hC (Set.mem_range_self x)
  have hu : Summable (fun n : ℕ => ((n:ℝ)+1) ^ (-a-1)) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -a-1 < -1 by linarith))
  refine ⟨_, (hu.mul_left R).mul_left C,?_⟩
  intro n s hs hr
  rw [term,norm_mul]
  refine mul_le_mul (hc _) ((bound (ha.trans hs) n).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hc 0))
  exact mul_le_mul hr.le (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
    (by positivity) ((norm_nonneg _).trans hr.le)

def series (A : ZMod N → ℂ) (s : ℂ) := ∑' n, term A n s

theorem converge (A : ZMod N → ℂ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n => term A n s) (series A s) := by
  obtain ⟨u,hu,h⟩ := majorant A (R := ‖s‖+1) (half_pos hs)
  exact (hu.of_norm_bounded (fun n => h n s (half_lt_self hs) (by linarith))).hasSum

theorem regular (A : ZMod N → ℂ) : AnalyticOnNhd ℂ (series A) {s | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU
  change 0 < s.re at hs
  obtain ⟨u,hu,h⟩ := majorant A (R := ‖s‖+1) (half_pos hs)
  let V := {z : ℂ | s.re / 2 < z.re} ∩ {z | ‖z‖ < ‖s‖+1}
  have hv : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ (series A) V := by
    refine differentiableOn_tsum_of_summable_norm (F := term A) hu ?_ hv (fun n z hz => h n z hz.1 hz.2)
    intro n
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have hn' : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
    unfold term diffPower
    fun_prop (disch := first | exact Or.inl hn | exact Or.inl hn' | assumption)
  exact (hd.differentiableAt (hv.mem_nhds ⟨half_lt_self hs,by simp⟩)).differentiableWithinAt

theorem ordinary (A : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => A (n+1) * ((n:ℂ)+1) ^ (-s)) (ZMod.LFunction A s) := by
  have h := (ZMod.LSeriesSummable_of_one_lt_re A hs).hasSum
  rw [ZMod.LFunction_eq_LSeries A hs]
  have ht := (hasSum_nat_add_iff 1 (g := LSeries (fun n => A n) s)
    (f := LSeries.term (fun n => A n) s)).mpr (by simpa [LSeries] using h)
  simpa [cpow_neg,div_eq_mul_inv] using ht

def shifted (A : ZMod N → ℂ) (x : ZMod N) := A (x-1)

theorem series_right (A : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    series A s = ZMod.LFunction (delta A) s + A 0 := by
  have h := ordinary (shifted A) hs
  have h0 : HasSum (fun n : ℕ => A (n+1) * ((n:ℂ)+1+1)^(-s))
      (ZMod.LFunction (shifted A) s - A 0) := by
    have ht := (hasSum_nat_add_iff 1 (g := ZMod.LFunction (shifted A) s - A 0)
      (f := fun n : ℕ => shifted A (n+1) * ((n:ℂ)+1)^(-s))).mpr (by simpa [shifted] using h)
    simpa [shifted] using ht
  have hd := (ordinary A hs).sub h
  have he : ZMod.LFunction (delta A) s = ZMod.LFunction A s - ZMod.LFunction (shifted A) s := by
    exact (ordinary (delta A) hs).unique (by simpa [delta,shifted,sub_mul] using hd)
  rw [he,show ∀ x y z : ℂ, x - y + z = x - (y - z) by intros; ring]
  unfold series
  exact HasSum.tsum_eq (by simpa [term,diffPower,mul_sub] using (ordinary A hs).sub h0)

theorem continuation (A : ZMod N → ℂ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n => term A n s) (ZMod.LFunction (delta A) s + A 0) := by
  have hd : Differentiable ℂ (fun z => ZMod.LFunction (delta A) z + A 0) :=
    (ZMod.differentiable_LFunction_of_sum_zero (delta_sum A)).add_const _
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  have he := (regular A).eqOn_of_preconnected_of_eventuallyEq
    (hd.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re))
    (convex_halfSpace_gt reLm.isLinear 0).isPreconnected (show (2:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (by filter_upwards [hV] with z hz using series_right A hz) (show s ∈ {z : ℂ | 0 < z.re} from hs)
  change series A s = ZMod.LFunction (delta A) s + A 0 at he
  rw [← he]
  exact converge A hs

end
end PhysicsLab.EMGeometry.Abel

-- Boundary
/-! The real error between the derivative majorant and the first
difference is nonnegative. Its total mass is t*zeta(1+t)-1, which tends
to zero. This gives the missing boundary value without interchanging a
limit with a conditionally convergent series. -/
namespace PhysicsLab.EMGeometry.Boundary
open Complex Filter Topology Set Abel
noncomputable section
variable {N : ℕ} [NeZero N]

def tangent (n : ℕ) (t : ℝ) : ℂ := t * ((n:ℂ)+1)^(-((t:ℂ)+1))

theorem real_error (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖tangent n t - diffPower n t‖ = (tangent n t - diffPower n t).re := by
  have hp : 0 ≤ (n:ℝ)+1 := by positivity
  have hq : 0 ≤ (n:ℝ)+1+1 := by positivity
  have he : tangent n t = ((t * ((n:ℝ)+1)^(-t-1) : ℝ):ℂ) := by
    rw [tangent,ofReal_mul,ofReal_cpow hp]
    push_cast
    ring_nf
  have hd : diffPower n t =
      ((((n:ℝ)+1)^(-t) - ((n:ℝ)+1+1)^(-t) : ℝ):ℂ) := by
    rw [ofReal_sub,ofReal_cpow hp,ofReal_cpow hq]
    simp [diffPower]
  have hh := bound (s := (t:ℂ)) ht n
  rw [hd,norm_real,Real.norm_eq_abs,norm_real,Real.norm_of_nonneg ht.le,ofReal_re] at hh
  rw [he,hd,← ofReal_sub,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans hh)),
    ofReal_re]

theorem tangent_sum (A : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => A (n+1) * tangent n t) (t * ZMod.LFunction A (t+1)) := by
  have h := (ordinary A (s := (t:ℂ)+1) (by simpa using ht)).mul_left (t:ℂ)
  simpa only [tangent,mul_left_comm] using h

theorem total_error {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => ‖tangent n t - diffPower n t‖) ((t * riemannZeta (t+1) - 1 : ℂ).re) := by
  have h₁ : HasSum (fun n => tangent n t) (t * riemannZeta (t+1)) := by
    simpa [ZMod.LFunction_modOne_eq] using tangent_sum (fun _ : ZMod 1 => (1:ℂ)) ht
  have h₂ : HasSum (fun n => diffPower n t) 1 := by
    simpa [term,delta,ZMod.LFunction_modOne_eq] using
      continuation (s := (t:ℂ)) (fun _ : ZMod 1 => (1:ℂ)) ht
  simpa only [real_error _ ht,reCLM_apply] using reCLM.hasSum (h₁.sub h₂)

theorem estimate (A : ZMod N → ℂ) {C : ℝ} (hc : ∀ x, ‖A x‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    ‖t * ZMod.LFunction A (t+1) - (ZMod.LFunction (delta A) t + A 0)‖ ≤
      C * (t * riemannZeta (t+1) - 1 : ℂ).re := by
  have h := (tangent_sum A ht).sub (continuation (s := (t:ℂ)) A ht)
  refine h.norm_le_of_bounded ((total_error ht).mul_left C) ?_
  intro n
  rw [term,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

theorem at_origin (A : ZMod N → ℂ) :
    ZMod.LFunction (delta A) 0 + A 0 = ∑ j, A j / N := by
  obtain ⟨C,hC⟩ := (finite_range (fun j => ‖A j‖)).bddAbove
  have hc : ∀ j, ‖A j‖ ≤ C := fun j => hC (mem_range_self j)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : Tendsto (fun t : ℝ => (t:ℂ)+1) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.add_const 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
    simpa using h.ne'
  have he := (ZMod.LFunction_residue_one A).comp h1
  have hz := riemannZeta_residue_one.comp h1
  simp only [Function.comp_def,add_sub_cancel_right] at he hz
  have hd := (ZMod.differentiable_LFunction_of_sum_zero
    (delta_sum A)).continuous.continuousAt.tendsto (x := 0)
  have hl := (he.sub ((hd.comp ht).add_const (A 0))).norm
  have hr := (continuous_re.continuousAt.tendsto.comp (hz.sub_const 1)).const_mul C
  have hx := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t) using estimate A hc h)
  symm
  simpa [sub_eq_zero] using hx

end
end PhysicsLab.EMGeometry.Boundary

-- Conductor
/-! For odd characters the only possible zeros at the origin come from
Euler factors removed in raising the level. Apply the functional equation
to the inverse character at zero, so no division by a root number is needed. -/
namespace PhysicsLab.EMGeometry.Conductor
open DirichletCharacter
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

omit [NeZero N] in
theorem odd_nontrivial (ho : χ.Odd) : χ ≠ 1 := by
  intro h
  apply ho.not_even
  rw [h]
  change (1 : DirichletCharacter ℂ N) (-1) = 1
  exact MulChar.one_apply isUnit_one.neg

theorem primitive_zero (ho : χ.Odd) (hp : χ.IsPrimitive) : LFunction χ 0 ≠ 0 := by
  have ht := odd_nontrivial ho
  have hn : N ≠ 1 := fun h => ht (level_one' χ h)
  have hi : IsPrimitive (χ⁻¹) := by
    rw [isPrimitive_def,conductor_inv]
    exact hp
  intro h
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hn),
    ho.gammaFactor_def,zero_add,Complex.Gammaℝ_one,div_one] at h
  have he := hi.completedLFunction_one_sub 0
  rw [sub_zero,inv_inv,h,mul_zero] at he
  apply LFunction_apply_one_ne_zero (show χ⁻¹ ≠ 1 from inv_ne_one.mpr ht)
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl one_ne_zero),he,zero_div]

omit [NeZero N] in
theorem primitive_odd (ho : χ.Odd) : χ.primitiveCharacter.Odd := by
  have he := χ.primitiveCharacter_apply_of_isCoprime (a := -1) (IsCoprime.neg_left_iff _ _ |>.mpr isCoprime_one_left)
  simp only [Int.cast_neg, Int.cast_one] at he
  exact he.trans ho

theorem level_zero (χ : DirichletCharacter ℂ N) [NeZero χ.conductor] :
    LFunction χ 0 = LFunction χ.primitiveCharacter 0 *
      ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p) := by
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := 0) (Or.inr zero_ne_one)
  simpa [changeLevel_primitiveCharacter] using he

theorem zero_iff (ho : χ.Odd) :
    LFunction χ 0 = 0 ↔ ∃ p ∈ N.primeFactors, χ.primitiveCharacter p = 1 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [level_zero,mul_eq_zero,or_iff_right (primitive_zero (primitive_odd ho) χ.primitiveCharacter_isPrimitive),
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,(sub_eq_zero.mp h).symm⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,sub_eq_zero.mpr h.symm⟩

theorem omit_prime (ho : χ.Odd) (hz : LFunction χ 0 = 0) :
    ∃ p ∈ N.primeFactors, ∃ φ : DirichletCharacter ℂ (N / p ^ N.factorization p),
      φ p = 1 ∧ changeLevel (Nat.ordCompl_dvd N p) φ = χ := by
  obtain ⟨p,hp,he⟩ := (zero_iff ho).mp hz
  let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  have ha := (mem_subgroupOfPrimitiveMapToOne_iff χ p).mpr he
  rw [subgroupOfPrimitiveMapToOne,Subgroup.mem_map] at ha
  obtain ⟨φ,hφ,hc⟩ := ha
  refine ⟨p,hp,φ,?_,hc⟩
  simpa only [mem_annihilator_iff,Set.mem_singleton_iff,forall_eq,ZMod.coe_unitOfCoprime] using hφ

end
end PhysicsLab.EMGeometry.Conductor

-- Bernoulli
/-! A finite primitive of a zero-mean periodic function converts the
boundary value into its first moment. For an odd Dirichlet character the
centered periodic Bernoulli sum is therefore minus its L-value at zero. -/
namespace PhysicsLab.EMGeometry.Bernoulli
open Boundary Abel DirichletCharacter
noncomputable section

variable {N : ℕ} [NeZero N]

def cumulative (f : ZMod N → ℂ) (x : ZMod N) : ℂ := ∑ j ∈ Finset.range (x.val+1), f j

theorem last (f : ZMod N → ℂ) (x : ZMod N) (h : x.val+1 = N) :
    cumulative f x = ∑ j, f j := by
  rw [cumulative,h]
  refine Finset.sum_bij (fun n _ => (n:ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)]
    exact congrArg ZMod.val he
  · intro j _
    exact ⟨j.val,Finset.mem_range.mpr j.val_lt,ZMod.natCast_zmod_val j⟩

theorem wrap (x : ZMod N) (h : x.val+1 = N) : x+1 = 0 := by
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_add_one,h,CharP.cast_eq_zero]

theorem next_val (x : ZMod N) (h : x.val+1 ≠ N) : (x+1).val = x.val+1 := by
  have : x.val+1 < N := lt_of_le_of_ne x.val_lt h
  conv_lhs => rw [← ZMod.natCast_zmod_val x,← Nat.cast_add_one,ZMod.val_natCast_of_lt this]

theorem difference (f : ZMod N → ℂ) (h : ∑ j, f j = 0) : delta (cumulative f) = f := by
  funext y
  obtain ⟨x,rfl⟩ := (Equiv.addRight (1 : ZMod N)).surjective y
  change cumulative f (x+1) - cumulative f (x+1-1) = f (x+1)
  rw [add_sub_cancel_right]
  by_cases hx : x.val+1 = N
  · rw [last f x hx,h,wrap x hx]
    simp [cumulative]
  · rw [cumulative,next_val x hx,Finset.sum_range_succ,Nat.cast_add_one,ZMod.natCast_zmod_val]
    simp [cumulative]

theorem moment (f : ZMod N → ℂ) (h : ∑ j, f j = 0) :
    ∑ j, (j.val:ℂ) * f j = -∑ j, cumulative f j := by
  have he : ∑ j, (j.val:ℂ) * cumulative f (j-1) = ∑ j, ((j+1).val:ℂ) * cumulative f j := by
    simpa using (Equiv.sum_comp (Equiv.addRight (1:ZMod N))
      (fun j => (j.val:ℂ) * cumulative f (j-1))).symm
  conv_lhs =>
    arg 2
    ext j
    rw [← difference f h,delta,mul_sub]
  rw [Finset.sum_sub_distrib,he,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val+1 = N
  · rw [last f j hj,h]
    ring
  · rw [next_val j hj,Nat.cast_add_one]
    ring

theorem first_moment (f : ZMod N → ℂ) (h : ∑ j, f j = 0) :
    ZMod.LFunction f 0 = -(∑ j, (j.val:ℂ) * f j) / N - f 0 := by
  have he := at_origin (cumulative f)
  rw [difference f h,← Finset.sum_div] at he
  rw [moment f h,neg_neg,← he]
  simp [cumulative]

def saw (x : ZMod N) : ℂ := if x = 0 then 0 else (x.val:ℂ) / N - 1/2

theorem centered (f : ZMod N → ℂ) (h : ∑ j, f j = 0) (h₀ : f 0 = 0) :
    (∑ j, f j * saw j) = -ZMod.LFunction f 0 := by
  have he (j : ZMod N) : f j * saw j = ((j.val:ℂ)*f j)/N - f j*(1/2) := by
    by_cases hj : j = 0
    · simp [hj,h₀]
    · rw [saw,if_neg hj]
      ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,h,first_moment f h,h₀]
  ring

theorem bernoulli_odd {χ : DirichletCharacter ℂ N} (ho : χ.Odd) :
    (∑ j, χ j * saw j) = -LFunction χ 0 := by
  have ht := Conductor.odd_nontrivial ho
  exact centered χ (χ.sum_eq_zero_of_ne_one ht) (χ.map_zero' (fun h => ht (level_one' χ h)))

theorem bernoulli_criterion {χ : DirichletCharacter ℂ N} (ho : χ.Odd) :
    (∑ j, χ j * saw j) = 0 ↔ ∃ p ∈ N.primeFactors, χ.primitiveCharacter p = 1 := by
  rw [bernoulli_odd ho,neg_eq_zero,Conductor.zero_iff ho]

theorem bernoulli_primitive {χ : DirichletCharacter ℂ N} (ho : χ.Odd) (hp : χ.IsPrimitive) :
    (∑ j, χ j * saw j) ≠ 0 := by
  rw [bernoulli_odd ho]
  exact neg_ne_zero.mpr (Conductor.primitive_zero ho hp)

end
end PhysicsLab.EMGeometry.Bernoulli

-- RationalZero
/-! All periodic coefficients, including a nonzero mean. Evaluation of
the Hurwitz zeta function at zero at every rational point of the circle. -/
namespace PhysicsLab.EMGeometry.RationalZero
open Bernoulli HurwitzZeta
noncomputable section
variable {N : ℕ} [NeZero N]

def point (x y : ZMod N) : ℂ := if x = y then 1 else 0

theorem evaluate (x : ZMod N) :
    ZMod.LFunction (point x) 0 = hurwitzZeta (ZMod.toAddCircle x) 0 := by
  simp [ZMod.LFunction,point]

theorem all_periodic (f : ZMod N → ℂ) :
    ZMod.LFunction f 0 =
      (∑ j, f j)/2 - (∑ j, (j.val:ℂ) * f j) / N - f 0 := by
  let c := ∑ j, f j
  let g := fun j => f j - c * point 0 j
  have hz : ∑ j, g j = 0 := by simp [g,c,Finset.sum_sub_distrib,point]
  have hm : ∑ j, (j.val:ℂ) * g j = ∑ j, (j.val:ℂ) * f j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 = j
    · subst j
      simp
    · simp [g,point,h]
  have he : ZMod.LFunction g 0 = ZMod.LFunction f 0 - c * ZMod.LFunction (point (0:ZMod N)) 0 := by
    simp only [ZMod.LFunction,g,neg_zero,Complex.cpow_zero,one_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,Finset.mul_sum]
  rw [evaluate,map_zero,hurwitzZeta_zero,riemannZeta_zero,first_moment g hz,hm] at he
  have hg : g 0 = f 0 - c := by simp [g,point]
  rw [hg] at he
  unfold c at he
  linear_combination -he

theorem rational_zero (x : ZMod N) :
    hurwitzZeta (ZMod.toAddCircle x) 0 =
      if x = 0 then -1/2 else 1/2 - (x.val:ℂ)/N := by
  rw [← evaluate,all_periodic]
  by_cases h : x = 0
  · subst x
    simp [point]
    ring
  · simp [point,h]

end
end PhysicsLab.EMGeometry.RationalZero

-- UnitKernel
/-! A zero convolution against the centered Bernoulli function on units
restricts the entire Fourier support. We work in additive coordinates
for the unit group. Translation by the element over -1 is ring negation,
not group inversion. -/
namespace PhysicsLab.EMGeometry.UnitKernel
open Uncertainty Bernoulli DirichletCharacter
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] {N : ℕ} [NeZero N]

def unitChar (χ : AddChar G ℂ) (e : G ≃+ Additive (ZMod N)ˣ) : (ZMod N)ˣ →* ℂˣ where
  toFun u := Units.mkOfMulEqOne (χ (e.symm (Additive.ofMul u))) (χ (-(e.symm (Additive.ofMul u))))
    (by rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one])
  map_one' := by
    apply Units.ext
    change χ (e.symm 0) = 1
    rw [map_zero,AddChar.map_zero_eq_one]
  map_mul' u v := by
    apply Units.ext
    change χ (e.symm (Additive.ofMul u + Additive.ofMul v)) =
      χ (e.symm (Additive.ofMul u)) * χ (e.symm (Additive.ofMul v))
    rw [map_add,AddChar.map_add_eq_mul]

def liftChar (χ : AddChar G ℂ) (e : G ≃+ Additive (ZMod N)ˣ) : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom (unitChar χ e)

def residue (e : G ≃+ Additive (ZMod N)ˣ) (x : G) : ZMod N := (Additive.toMul (e x)).val

def minus (e : G ≃+ Additive (ZMod N)ˣ) : G := e.symm (Additive.ofMul (-1))

omit [NeZero N] in
theorem lift_apply (χ : AddChar G ℂ) (e : G ≃+ Additive (ZMod N)ˣ) (x : G) :
    liftChar χ e (residue e x) = χ x := by
  unfold liftChar residue
  rw [MulChar.ofUnitHom_coe]
  change χ (e.symm (e x)) = _
  rw [e.symm_apply_apply]

omit [NeZero N] in
theorem minus_residue (e : G ≃+ Additive (ZMod N)ˣ) : residue e (minus e) = -1 := by
  rw [residue,minus,e.apply_symm_apply]
  rfl

variable [Fintype G]

theorem symbol_eq (χ : AddChar G ℂ) (e : G ≃+ Additive (ZMod N)ˣ) :
    ∑ x, χ x * saw (residue e x) = ∑ a, liftChar χ e a * saw a := by
  refine Fintype.sum_of_injective (residue e)
    (fun x y h => e.injective (Additive.toMul.injective (Units.ext h))) _ _ ?_ ?_
  · intro a ha
    rw [MulChar.map_nonunit,zero_mul]
    intro h
    exact ha ⟨e.symm (Additive.ofMul h.unit),by rw [residue,e.apply_symm_apply]; exact h.unit_spec⟩
  · intro x
    rw [lift_apply]

theorem correlation (W K : G → ℂ) (χ : AddChar G ℂ) :
    (∑ m, (∑ x, W x * K (x+m)) * χ m) = transform W χ * (∑ z, χ z * K z) := by
  simp only [transform,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.addLeft x) (fun z => W x * χ (-x) * (χ z * K z))]
  apply Finset.sum_congr rfl
  intro m _
  change W x * K (x+m) * χ m = W x * χ (-x) * (χ (x+m) * K (x+m))
  rw [mul_assoc (W x),mul_assoc (W x),← mul_assoc (χ (-x)),← AddChar.map_add_eq_mul,
    neg_add_cancel_left,mul_comm (χ m)]

omit [NeZero N] in
theorem odd_support (W : G → ℂ) (e : G ≃+ Additive (ZMod N)ˣ)
    (hw : ∀ x, W (x + minus e) = -W x) (χ : AddChar G ℂ) (hc : transform W χ ≠ 0) :
    (liftChar χ e).Odd := by
  have ht := Reduction.translate (minus e) W χ
  have he : transform (fun x => W (x + minus e)) χ = -transform W χ := by
    simp [transform,hw]
  change liftChar χ e (-1) = -1
  rw [← minus_residue e,lift_apply]
  apply mul_left_cancel₀ hc
  rw [← ht,he,mul_neg_one]

def null (W : G → ℂ) (e : G ≃+ Additive (ZMod N)ˣ) : Prop :=
  ∀ m, ∑ x, W x * saw (residue e (x+m)) = 0

theorem support_prime (W : G → ℂ) (e : G ≃+ Additive (ZMod N)ˣ)
    (hw : ∀ x, W (x + minus e) = -W x) (h : null W e)
    (χ : AddChar G ℂ) (hc : transform W χ ≠ 0) :
    ∃ p ∈ N.primeFactors, ∃ φ : DirichletCharacter ℂ (N / p ^ N.factorization p),
      φ p = 1 ∧ ∀ x, χ x = φ (ZMod.cast (residue e x)) := by
  have ho := odd_support W e hw χ hc
  have he := correlation W (fun x => saw (residue e x)) χ
  unfold null at h
  simp only [h,zero_mul,Finset.sum_const_zero,symbol_eq,bernoulli_odd ho] at he
  have hz := neg_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)
  obtain ⟨p,hp,φ,hφ,hl⟩ := Conductor.omit_prime ho hz
  refine ⟨p,hp,φ,hφ,fun x => ?_⟩
  rw [← lift_apply χ e x,← hl]
  exact changeLevel_eq_cast_of_dvd φ _ (Additive.toMul (e x))

end
end PhysicsLab.EMGeometry.UnitKernel

-- PrimePower
/-! Prime powers need no sparsity assumption or CRT input. Unit tests alone
force symmetry of an arbitrary complex weight under ring negation. -/
namespace PhysicsLab.EMGeometry.PrimePower
open UnitKernel Bernoulli Uncertainty
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Fintype G]

theorem no_odd_kernel (e : G ≃+ Additive (ZMod N)ˣ)
    (W : G → ℂ) (hw : ∀ x, W (x+minus e) = -W x) (h : UnitKernel.null W e)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hn : N = p^k) : W = 0 := by
  by_contra hne
  obtain ⟨χ,hχ⟩ := PhysicsLab.EMGeometry.Maximal.detects W hne
  obtain ⟨q,hq,φ,_,he⟩ := support_prime W e hw h χ hχ
  rw [hn,Nat.primeFactors_prime_pow hk hp,Finset.mem_singleton] at hq
  subst q
  have h1 : N / p^N.factorization p = 1 := by
    rw [hn,hp.factorization_pow,Finsupp.single_eq_same,Nat.div_self (pow_pos hp.pos k)]
  have htriv : ∀ x, χ x = χ 0 := by
    intro x
    rw [he,he 0]
    congr 1
    have : Subsingleton (ZMod (N / p^N.factorization p)) := by rw [h1]; infer_instance
    exact Subsingleton.elim _ _
  have ho := odd_support W e hw χ hχ
  change liftChar χ e (-1) = -1 at ho
  rw [← minus_residue e,lift_apply,htriv,AddChar.map_zero_eq_one] at ho
  norm_num at ho

omit [NeZero N] in
theorem translated (W : G → ℂ) (e : G ≃+ Additive (ZMod N)ˣ) (h : UnitKernel.null W e) (u : G) :
    UnitKernel.null (fun x => W x - W (x+u)) e := by
  intro m
  simp only [sub_mul,Finset.sum_sub_distrib]
  have he := Equiv.sum_comp (Equiv.addRight u) (fun x => W x * saw (residue e (x+(m-u))))
  simp only [Equiv.coe_addRight,show ∀ x : G, x+u+(m-u) = x+m by intros; abel] at he
  rw [he,h,h,sub_zero]

theorem symmetric (F : (ZMod N)ˣ → ℂ)
    (h : ∀ m : (ZMod N)ˣ, ∑ a : (ZMod N)ˣ, F a * saw ((a:ZMod N) * (m:ZMod N)) = 0)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hn : N = p^k) (a : (ZMod N)ˣ) :
    F (-a) = F a := by
  let e := AddEquiv.refl (Additive (ZMod N)ˣ)
  let W : Additive (ZMod N)ˣ → ℂ := fun x => F (Additive.toMul x)
  have hu : UnitKernel.null W e := by
    intro m
    exact (Equiv.sum_comp Additive.toMul (fun a : (ZMod N)ˣ =>
      F a * saw ((a:ZMod N) * (Additive.toMul m).val))).trans (h _)
  have hm (x : Additive (ZMod N)ˣ) : W (x+minus e) = F (-(Additive.toMul x)) := by
    change F (Additive.toMul x * (-1)) = _
    rw [mul_neg_one]
  have hw (x : Additive (ZMod N)ˣ) : W (x+minus e) - W (x+minus e+minus e) = -(W x-W (x+minus e)) := by
    rw [hm,hm]
    change _ - F (-(Additive.toMul x * (-1))) = _
    rw [mul_neg_one,neg_neg]
    exact (neg_sub _ _).symm
  have he := no_odd_kernel e _ hw (translated W e hu (minus e)) hp hk hn
  have hh := congrFun he (Additive.ofMul a)
  change F a - W (Additive.ofMul a + minus e) = 0 at hh
  rw [hm] at hh
  exact (sub_eq_zero.mp hh).symm

end
end PhysicsLab.EMGeometry.PrimePower

-- CRTOrder
/-! From the actual Bernoulli equations to a small order. Supply a
coordinate equivalence for the units and its behavior upon reduction
away from each prime power. These conditions concern residues only. -/
namespace PhysicsLab.EMGeometry.CRTOrder
open UnitKernel Uncertainty SparseOrder PhysicsLab.EMGeometry.Maximal Function
open scoped Classical
noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def joint (χ : AddChar G ℂ) (ψ : AddChar H ℂ) : AddChar (G × H) ℂ where
  toFun x := χ x.1 * ψ x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul]; ring

theorem separate [Fintype G] [Fintype H] (W : G × H → ℂ)
    (χ : AddChar G ℂ) (ψ : AddChar H ℂ) :
    transform W (joint χ ψ) = transform (partialCoeff W χ) ψ := by
  simp only [transform,partialCoeff,Fintype.sum_prod_type,Finset.sum_mul,joint,
    AddChar.coe_mk,Prod.fst_neg,Prod.snd_neg,mul_assoc]
  rw [Finset.sum_comm]

variable {ι κ : Type} [Fintype ι] {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
variable {Y : κ → Type} [∀ j, AddCommGroup (Y j)] [Fintype (∀ j, Y j)] {N : ℕ} [NeZero N]

def away (p : ℕ) (e : (∀ i, X i) × (∀ j, Y j) ≃+ Additive (ZMod N)ˣ)
    (x : (∀ i, X i) × (∀ j, Y j)) : ZMod (N / p^N.factorization p) := ZMod.cast (residue e x)

def coordinates (e : (∀ i, X i) × (∀ j, Y j) ≃+ Additive (ZMod N)ˣ)
    (a : ι → ∀ i, X i) (d : ι → ∀ j, Y j) : Prop :=
  ∀ p ∈ N.primeFactors,
    (∃ i, (∀ x : X i, away p e (Pi.single i x,0) = 1) ∧ away p e (a i,d i) = p) ∨
    ∃ j, ∀ y z, (∀ k, k ≠ j → y k = z k) → away p e (0,y) = away p e (0,z)

theorem exclusion (e : (∀ i, X i) × (∀ j, Y j) ≃+ Additive (ZMod N)ˣ)
    (a : ι → ∀ i, X i) (d : ι → ∀ j, Y j) (hc : coordinates e a d)
    (W : (∀ i, X i) × (∀ j, Y j) → ℂ) (hw : ∀ x, W (x+minus e) = -W x)
    (h : UnitKernel.null W e) : excluded W a d := by
  intro χ ψ hχ
  rw [← separate] at hχ
  obtain ⟨p,hp,φ,hφ,he⟩ := support_prime W e hw h _ hχ
  have eqn (x y) : χ x * ψ y = φ (away p e (x,y)) := he (x,y)
  rcases hc p hp with ⟨i,hi,ha⟩|⟨j,hj⟩
  · left
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x => ?_⟩,?_⟩
    · simpa only [hi,AddChar.map_zero_eq_one,mul_one,map_one] using eqn (Pi.single i x) 0
    · rw [eqn,ha,hφ]
  · right
    refine ⟨j,fun y z hy => ?_⟩
    simpa using (eqn 0 y).trans ((congrArg φ (hj y z hy)).trans (eqn 0 z).symm)

theorem bernoulli_order (e : (∀ i, X i) × (∀ j, Y j) ≃+ Additive (ZMod N)ˣ)
    (a : ι → ∀ i, X i) (d : ι → ∀ j, Y j) (hc : coordinates e a d)
    (W : (∀ i, X i) × (∀ j, Y j) → ℂ) (hw : ∀ x, W (x+minus e) = -W x)
    (h : UnitKernel.null W e) (hne : W ≠ 0)
    (b : ℕ) (hb : ∀ s : Finset ι, 2^s.card ≤ b * Nat.card (∀ i : s, X i.val))
    (hs : ∀ j, b * (support W).ncard < Nat.card (Y j)) :
    ∃ χ, partialCoeff W χ ≠ 0 ∧ ∃ i ∈ omitted χ,
      addOrderOf (d i) ≤ (omitted χ).card * ((support W).ncard / Nat.card (∀ z : omitted χ, X z.val)) :=
  small_order W hne a d (exclusion e a d hc W hw h) b hb hs

end
end PhysicsLab.EMGeometry.CRTOrder

-- Factors
/-! Realize unit coordinates by full prime powers. Ring homomorphisms
out of a residue ring are unique, so the projections from the Chinese
remainder equivalence are the canonical casts, independent of the
construction of the equivalence. -/
namespace PhysicsLab.EMGeometry.Factors
open UnitKernel CRTOrder
open scoped Classical
noncomputable section

variable {N : ℕ}
abbrev Primes (N : ℕ) := ↥N.primeFactors
def power (i : Primes N) : ℕ := i.val ^ N.factorization i.val
abbrev U (i : Primes N) := Additive (ZMod (power i))ˣ

theorem prime (i : Primes N) : i.val.Prime := Nat.prime_of_mem_primeFactors i.property

instance nonzero (i : Primes N) : NeZero (power i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩

variable [NeZero N]

theorem divides (i : Primes N) : power i ∣ N := by
  have h := Finset.dvd_prod_of_mem (fun p : Primes N => power p) (Finset.mem_univ i)
  exact h.trans (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N)).symm.dvd

def ringMap (i : Primes N) : ZMod N →+* ZMod (power i) := ZMod.castHom (divides i) _

theorem project (x : ZMod N) (i : Primes N) :
    ZMod.equivPi N (NeZero.ne N) x i = ringMap i x :=
  RingHom.congr_fun (Subsingleton.elim
    ((Pi.evalRingHom (fun i : Primes N => ZMod (power i)) i).comp
      (ZMod.equivPi N (NeZero.ne N)).toRingHom) (ringMap i)) x

theorem project_away {p : ℕ} (hp : p.Prime) (x y : ZMod N)
    (h : ∀ i : Primes N, i.val ≠ p → ringMap i x = ringMap i y) :
    (ZMod.cast x : ZMod (N / p^N.factorization p)) = ZMod.cast y := by
  let M := N / p^N.factorization p
  have hd : M ∣ N := Nat.ordCompl_dvd N p
  let : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  apply (ZMod.equivPi M (NeZero.ne M)).injective
  funext j
  rw [project,project]
  have hj := Nat.mem_primeFactors.mp j.property
  let i : Primes N := ⟨j.val,Nat.mem_primeFactors.mpr ⟨hj.1,hj.2.1.trans hd,NeZero.ne N⟩⟩
  have hi : i.val ≠ p := fun he => (hp.coprime_iff_not_dvd.mp
    (Nat.coprime_ordCompl hp (NeZero.ne N))) (dvd_trans he.symm.dvd (show i.val ∣ M from hj.2.1))
  have hdiv : power j ∣ power i := pow_dvd_pow _ ((Nat.factorization_le_iff_dvd
    (NeZero.ne M) (NeZero.ne N)).mpr hd j.val)
  have he : (ringMap j).comp (ZMod.castHom hd (ZMod M)) =
      (ZMod.castHom hdiv (ZMod (power j))).comp (ringMap i) := Subsingleton.elim _ _
  exact (RingHom.congr_fun he x).trans ((congrArg (ZMod.castHom hdiv (ZMod (power j)))
    (h i hi)).trans (RingHom.congr_fun he y).symm)

def full (N : ℕ) [NeZero N] : Additive (ZMod N)ˣ ≃+ (∀ i : Primes N, U i) :=
  (MulEquiv.toAdditive ((Units.mapEquiv
    (ZMod.equivPi N (NeZero.ne N)).toMulEquiv).trans MulEquiv.piUnits)).trans
      (AddEquiv.piAdditive _)

def cut (s : Finset (Primes N)) : (∀ i : Primes N, U i) ≃+
    (∀ i : s, U i.val) × (∀ j : {i // i ∉ s}, U j.val) where
  toEquiv := Equiv.piEquivPiSubtypeProd (· ∈ s) U
  map_add' _ _ := rfl

def combine (s : Finset (Primes N)) :
    (∀ i : s, U i.val) × (∀ j : {i // i ∉ s}, U j.val) ≃+ Additive (ZMod N)ˣ :=
  ((full N).trans (cut s)).symm

theorem recovers (s : Finset (Primes N)) (x) (i : Primes N) :
    ringMap i (residue (combine s) x) =
      (Additive.toMul ((cut s).symm x i)).val := by
  rw [← project]
  change (Additive.toMul (full N (combine s x) i)).val = _
  unfold combine
  rw [AddEquiv.symm_trans_apply,AddEquiv.apply_symm_apply]

def direction (p i : Primes N) : U i :=
  if h : p = i then 0 else Additive.ofMul (ZMod.unitOfCoprime p.val
    (((Nat.coprime_primes (prime p) (prime i)).mpr (fun e => h (Subtype.ext e))).pow_right _))

omit [NeZero N] in
theorem direction_apply (p i : Primes N) (h : p ≠ i) :
    (Additive.toMul (direction p i)).val = (p.val : ZMod (power i)) := by
  rw [direction,dif_neg h]
  exact ZMod.coe_unitOfCoprime _ (((Nat.coprime_primes (prime p) (prime i)).mpr
    (fun e => h (Subtype.ext e))).pow_right _)

theorem direction_lift (s : Finset (Primes N)) (p : Primes N) :
    away p.val (combine s) (cut s (direction p)) = p.val := by
  have he := project_away (prime p) (residue (combine s) (cut s (direction p))) (p.val:ZMod N)
    (fun i hi => by
      rw [recovers,AddEquiv.symm_apply_apply,direction_apply p i
        (fun e => hi (congrArg Subtype.val e.symm)),map_natCast])
  refine he.trans ?_
  exact map_natCast (ZMod.castHom (Nat.ordCompl_dvd N p.val) _) p.val

omit [NeZero N] in
theorem inside (s : Finset (Primes N)) (x) (i : s) : (cut s).symm x i.val = x.1 i :=
  congrArg (fun v => v.1 i) ((cut s).apply_symm_apply x)

omit [NeZero N] in
theorem outside (s : Finset (Primes N)) (x) (i : {p // p ∉ s}) :
    (cut s).symm x i.val = x.2 i :=
  congrArg (fun v => v.2 i) ((cut s).apply_symm_apply x)

theorem kill (s : Finset (Primes N)) (i : s) (x : U i.val) :
    away i.val.val (combine s) (Pi.single i x,0) = 1 := by
  have he := project_away (prime i.val) (residue (combine s) (Pi.single i x,0)) 1 (by
    intro p hp
    rw [recovers,map_one]
    by_cases hs : p ∈ s
    · have hn : (⟨p,hs⟩ : s) ≠ i := fun e => hp (congrArg (fun a : s => a.val.val) e)
      rw [inside s _ ⟨p,hs⟩]
      simp only [Pi.single_eq_of_ne hn]
      rfl
    · rw [outside s _ ⟨p,hs⟩]
      rfl)
  exact he.trans (map_one (ZMod.castHom (Nat.ordCompl_dvd N i.val.val) _))

theorem ignore (s : Finset (Primes N)) (j : {p // p ∉ s})
    (y z : ∀ i : {p // p ∉ s}, U i.val) (h : ∀ k, k ≠ j → y k = z k) :
    away j.val.val (combine s) (0,y) = away j.val.val (combine s) (0,z) := by
  apply project_away (prime j.val)
  intro p hp
  rw [recovers,recovers]
  by_cases hs : p ∈ s
  · rw [inside s _ ⟨p,hs⟩,inside s _ ⟨p,hs⟩]
  · rw [outside s _ ⟨p,hs⟩,outside s _ ⟨p,hs⟩]
    exact congrArg (fun x => (Additive.toMul x).val)
      (h ⟨p,hs⟩ (fun e => hp (congrArg (fun a : {p // p ∉ s} => a.val.val) e)))

def smallPart (s : Finset (Primes N)) (i : s) := (cut s (direction i.val)).1
def largePart (s : Finset (Primes N)) (i : s) := (cut s (direction i.val)).2

theorem realize (s : Finset (Primes N)) :
    coordinates (combine s) (smallPart s) (largePart s) := by
  intro p hp
  let q : Primes N := ⟨p,hp⟩
  by_cases hs : q ∈ s
  · refine Or.inl ⟨⟨q,hs⟩,?_,direction_lift s q⟩
    intro x
    convert! kill s ⟨q,hs⟩ x using 5
  · exact Or.inr ⟨⟨q,hs⟩,ignore s ⟨q,hs⟩⟩

end
end PhysicsLab.EMGeometry.Factors

-- FactorSize
/-! The small-factor cost is one at odd level and at most two in
general, because only the factor over two can have a trivial unit group. -/
namespace PhysicsLab.EMGeometry.FactorSize
open Factors Finset
open scoped Classical
noncomputable section

variable {N : ℕ}

def fee (N : ℕ) := if 2 ∣ N then 2 else 1

def small (N n : ℕ) := (univ : Finset (Primes N)).filter fun i =>
  (power i).totient ≤ fee N * n

theorem count (i : Primes N) : Nat.card (U i) = (power i).totient := by
  rw [Nat.card_congr Additive.toMul,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

theorem size (i : Primes N) (hi : Nat.card (U i) < 2) : i.val = 2 := by
  have hp := prime i
  obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp i.property
  have hl : i.val ≤ power i := Nat.le_self_pow (hp.factorization_pos_of_dvd hn hd).ne' _
  rw [count] at hi
  have hpos := Nat.totient_pos.mpr (hp.pos.trans_le hl)
  by_contra h
  obtain ⟨k,hk⟩ := Nat.totient_even (show 2 < power i by have := hp.two_le; omega)
  omega

theorem prod_bound {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ i ∈ s, 2 ≤ f i) :
    2^s.card ≤ ∏ i ∈ s, f i := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) h

theorem total (s : Finset (Primes N)) (t : Finset s) :
    Nat.card (∀ i : t, U i.val.val) = ∏ i ∈ t, (power i.val).totient := by
  rw [Nat.card_pi,prod_subtype t (fun _ => Iff.rfl) (fun i => (power i.val).totient)]
  exact prod_congr rfl fun i _ => count _

theorem cost (s : Finset (Primes N)) (t : Finset s) :
    2^t.card ≤ fee N * Nat.card (∀ i : t, U i.val.val) := by
  let f : s → ℕ := fun i => Nat.card (U i.val)
  have he : Nat.card (∀ i : t, U i.val.val) = ∏ i ∈ t, f i :=
    (Nat.card_pi).trans (prod_subtype t (fun _ => Iff.rfl) f).symm
  rw [he]
  by_cases h : ∀ i ∈ t, 2 ≤ f i
  · exact (prod_bound t f h).trans (Nat.le_mul_of_pos_left _ (by unfold fee; split <;> omega))
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  have hv := size i.val hi'
  have hd : 2 ∣ N := hv ▸ (Nat.mem_primeFactors.mp i.val.property).2.1
  have hb : ∀ j ∈ t.erase i, 2 ≤ f j := by
    intro j hj
    by_contra! h'
    exact (mem_erase.mp hj).1 (Subtype.ext (Subtype.ext ((size j.val h').trans hv.symm)))
  have hp := prod_bound _ _ hb
  have hf : 0 < f i := Nat.card_pos
  rw [fee,if_pos hd,← t.prod_erase_mul f hi,← card_erase_add_one hi,pow_succ']
  exact Nat.mul_le_mul_left _ (hp.trans (Nat.le_mul_of_pos_right _ hf))

def largeProduct (s : Finset (Primes N)) := ∏ i : {i // i ∉ s}, power i.val

theorem order_divides (s : Finset (Primes N)) (i : s) :
    largeProduct s ∣ i.val.val ^ addOrderOf (largePart s i) - 1 := by
  unfold largeProduct
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact Nat.isCoprime_iff_coprime.mpr
      (Nat.pairwise_coprime_pow_primeFactors_factorization (show x.val ≠ y.val from
        fun he => hxy (Subtype.ext he)))
  intro j _
  have hj : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
  let k := addOrderOf (largePart s i)
  have hh : k • direction i.val j.val = 0 :=
    congrFun (addOrderOf_nsmul_eq_zero (largePart s i)) j
  have hv := congrArg (fun x : U j.val => (Additive.toMul x).val) hh
  rw [toMul_nsmul,Units.val_pow_eq_pow_val,direction_apply _ _ hj] at hv
  rw [Int.natCast_dvd_natCast,← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (prime i.val).pos),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  exact hv

end
end PhysicsLab.EMGeometry.FactorSize

-- ArithmeticOrder
/-! No coordinate or character input remains. A complex odd weight on
the units with zero unit tests forces an explicit bounded divisor search.
The input n is an upper bound, so it may be fixed before seeing W. -/
namespace PhysicsLab.EMGeometry.ArithmeticOrder
open Factors FactorSize Bernoulli UnitKernel CRTOrder Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 280000

variable {N : ℕ} [NeZero N]

def search (n : ℕ) (s : Finset (Primes N)) : Prop :=
  ∃ t : Finset ↥s, ∃ i ∈ t, ∃ k : ℕ, 0 < k ∧
    k ≤ t.card * (n / ∏ j ∈ t, (power j.val).totient) ∧
    largeProduct s ∣ i.val.val ^ k - 1

def candidate (N n : ℕ) : Prop := search n (small N n)

def tests (W : (ZMod N)ˣ → ℂ) : Prop :=
  ∀ m : (ZMod N)ˣ, ∑ a : (ZMod N)ˣ, W a * saw ((a:ZMod N) * (m:ZMod N)) = 0

omit [NeZero N] in
theorem support_pull {G : Type} (e : G ≃ (ZMod N)ˣ) (W : (ZMod N)ˣ → ℂ) :
    (support (W ∘ e)).ncard = (support W).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem pull {G : Type} [AddCommGroup G] [Fintype G] (u : G ≃+ Additive (ZMod N)ˣ)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hne : W ≠ 0) :
    ∃ V : G → ℂ, V ≠ 0 ∧ (∀ x, V (x+minus u) = -V x) ∧ UnitKernel.null V u ∧
      (support V).ncard = (support W).ncard := by
  let e := u.toEquiv.trans Additive.toMul
  let V := W ∘ e
  have hv : V ≠ 0 := by
    intro hv
    apply hne
    funext a
    obtain ⟨x,rfl⟩ := e.surjective a
    exact congrFun hv x
  have ho : ∀ x, V (x + minus u) = -V x := by
    intro x
    change W (Additive.toMul (u (x+u.symm (Additive.ofMul (-1))))) = -W (e x)
    rw [map_add,AddEquiv.apply_symm_apply]
    change W (e x * (-1)) = -W (e x)
    rw [mul_neg_one,hw]
  have hz : UnitKernel.null V u := by
    intro m
    refine Eq.trans ?_ ((Equiv.sum_comp e (fun a => W a * saw (a.val * (e m).val))).trans (h _))
    apply Finset.sum_congr rfl
    intro x _
    rw [residue,map_add]
    rfl
  exact ⟨V,hv,ho,hz,support_pull e W⟩

omit [NeZero N] in
theorem change_enumeration {G : Type} [AddCommGroup G] (W : G → ℂ)
    (e : G ≃+ Additive (ZMod N)ˣ) {a b : Fintype G}
    (h : @UnitKernel.null G _ N a W e) : @UnitKernel.null G _ N b W e := by
  rw [Subsingleton.elim b a]
  exact h

theorem search_of_product (n : ℕ) (s : Finset (Primes N))
    (V : (∀ i : s, U i.val) × (∀ i : {p // p ∉ s}, U i.val) → ℂ)
    (hv : V ≠ 0) (ho : ∀ x, V (x+minus (combine s)) = -V x)
    (hz : UnitKernel.null V (combine s)) (hsize : (support V).ncard ≤ n)
    (hl : ∀ j : {i // i ∉ s}, fee N * (support V).ncard < Nat.card (U j.val)) :
    search n s := by
  obtain ⟨χ,_,i,hi,hd⟩ := bernoulli_order (combine s) (smallPart s) (largePart s)
    (realize s) V ho (change_enumeration _ _ hz) hv (fee N) (cost s) hl
  rw [total] at hd
  exact ⟨PhysicsLab.EMGeometry.Maximal.omitted χ,i,hi,addOrderOf (largePart s i),addOrderOf_pos (largePart s i),hd.trans
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right hsize)),order_divides s i⟩

theorem bound (n : ℕ) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ n) (hne : W ≠ 0) : candidate N n := by
  let s := small N n
  obtain ⟨V,hv,ho,hz,hsz⟩ := pull (combine s) W hw h hne
  have hsize := hsz.trans_le hs
  have hl (j : {i // i ∉ s}) : fee N * (support V).ncard < Nat.card (U j.val) := by
    rw [count]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hsize)
    exact lt_of_not_ge fun h' => j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
  exact search_of_product n s V hv ho hz hsize hl

theorem separate (n : ℕ) (hc : ¬candidate N n) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ n) :
    ∀ a, W a = W (-a) := by
  let V := fun a => W a - W (-a)
  have ho (a) : V (-a) = -V a := by simp [V]
  have hv : tests V := by
    intro m
    simp only [V,sub_mul,Finset.sum_sub_distrib]
    have he := Equiv.sum_comp (Equiv.neg (ZMod N)ˣ)
      (fun a => W a * saw (a.val * (-m).val))
    simp only [Equiv.neg_apply,Units.val_neg,neg_mul_neg] at he
    rw [he,h m,← Units.val_neg,h (-m),sub_zero]
  have hz : V = 0 := by_contra fun ne => hc (bound n V ho hv hs ne)
  exact fun a => sub_eq_zero.mp (congrFun hz a)

omit [NeZero N] in
theorem least_factor (n : ℕ) (hp : ∀ i : Primes N, fee N * n < (power i).totient) :
    ¬candidate N n := by
  rintro ⟨_,i,_,_⟩
  exact (hp i.val).not_ge (Finset.mem_filter.mp i.property).2

end
end PhysicsLab.EMGeometry.ArithmeticOrder

-- Uniform
/-! For every fixed support bound only finitely many moduli can fail
unit-test separation. The factorial cutoff is deliberately coarse. The
sharper divisor test preceding it is suited to exact finite enumeration. -/
namespace PhysicsLab.EMGeometry.Uniform
open Factors FactorSize ArithmeticOrder Function
open scoped Classical
noncomputable section

def cutoff (u : ℕ) := (2*u).factorial * ((u+1)^(u/2) - 1)

theorem doubling (k : ℕ) : 2*k ≤ 2^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

variable {N : ℕ}

theorem exponent (s : Finset (Primes N)) (t : Finset s) (n k : ℕ)
    (hk : k ≤ t.card * (n / ∏ j ∈ t, (power j.val).totient)) :
    k ≤ fee N * n / 2 := by
  let D := ∏ j ∈ t, (power j.val).totient
  have hc : 2*t.card ≤ fee N * D :=
    (doubling _).trans (by unfold D; rw [← total]; exact cost s t)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    k * 2 ≤ t.card * (n / D) * 2 := Nat.mul_le_mul_right _ hk
    _ = 2*t.card*(n/D) := by ring
    _ ≤ fee N * D * (n/D) := Nat.mul_le_mul_right _ hc
    _ ≤ fee N * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem small_bound (n : ℕ) (i : small N n) :
    i.val.val ≤ fee N*n+1 ∧ power i.val ≤ 2*(fee N*n) := by
  have hp := prime i.val
  obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp i.val.property
  have hh := (Finset.mem_filter.mp i.property).2
  have he := hp.factorization_pos_of_dvd hn hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [power,hk,Nat.totient_prime_pow_succ hp] at hh
  have h1 := Nat.one_le_pow k _ hp.pos
  have h2 := hp.two_le
  have h3 := (Nat.le_mul_of_pos_left _ h1).trans hh
  refine ⟨by omega,?_⟩
  rw [power,hk,pow_succ]
  calc
    _ ≤ i.val.val^k * (2*(i.val.val-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(i.val.val^k*(i.val.val-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem factor_small (N n : ℕ) :
    (∏ i : small N n, power i.val) ∣ (2*(fee N*n)).factorial := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ h
    exact Nat.isCoprime_iff_coprime.mpr
      (Nat.pairwise_coprime_pow_primeFactors_factorization (show i.val ≠ j.val from
        fun e => h (Subtype.ext e)))
  intro i _
  rw [Int.natCast_dvd_natCast]
  exact Nat.dvd_factorial (Nat.pos_of_ne_zero (NeZero.ne _)) (small_bound _ i).2

theorem factor_large (n : ℕ) (hc : candidate N n) :
    largeProduct (small N n) ≤ (fee N*n+1)^(fee N*n/2) - 1 := by
  obtain ⟨t,i,_,k,hk,hl,hd⟩ := hc
  have hp := (prime i.val).one_lt
  have he := exponent _ t n k hl
  have hv := Nat.one_lt_pow hk.ne' hp
  refine (Nat.le_of_dvd (by omega : 0 < i.val.val^k-1) hd).trans (Nat.sub_le_sub_right ?_ 1)
  exact (Nat.pow_le_pow_left (small_bound n i).1 k).trans (Nat.pow_le_pow_right (by omega) he)

variable [NeZero N]

theorem finite_cutoff (n : ℕ) (hc : candidate N n) : N ≤ cutoff (fee N*n) := by
  have he : (∏ i : small N n, power i.val) * largeProduct (small N n) = N := by
    convert! (Fintype.prod_subtype_mul_prod_subtype (· ∈ small N n) power).trans
      (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N)).symm using 4
  exact he.symm.le.trans (Nat.mul_le_mul
    (Nat.le_of_dvd (Nat.factorial_pos _) (factor_small N n)) (factor_large n hc))

theorem uniform_symmetry (n : ℕ) (hn : cutoff (fee N*n) < N) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ n) :
    ∀ a, W a = W (-a) :=
  separate n (fun hc => hn.not_ge (finite_cutoff n hc)) W h hs

theorem uniform_all (n : ℕ) (hn : cutoff (2*n) < N) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ n) :
    ∀ a, W a = W (-a) := by
  apply uniform_symmetry n _ W h hs
  have he : fee N*n ≤ 2*n := Nat.mul_le_mul_right _ (by unfold fee; split <;> omega)
  apply lt_of_le_of_lt _ hn
  unfold cutoff
  refine Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.sub_le_sub_right ?_ 1)
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

end
end PhysicsLab.EMGeometry.Uniform

-- OddSlices
/-! If the evaluation fiber at one has an odd member, translating the
odd slice by minus that member gives a disjoint equally large subset of
the same fiber. A power equal to the sign element rules out the slice. -/
namespace PhysicsLab.EMGeometry.OddSlices
open Slices Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def oddSlice (x z : G) := (fiber x 1).filter fun ψ => ψ z = -1

def allowance (x z : G) : ℕ :=
  if ∃ k : ℕ, k • x = z then 0 else Fintype.card G / addOrderOf x

theorem doubling (x z : G) : 2 * (oddSlice x z).card ≤ (fiber x 1).card := by
  by_cases h : (oddSlice x z).Nonempty
  · obtain ⟨φ,hφ⟩ := h
    let f := Equiv.subRight φ
    have mem {ψ : AddChar G ℂ} (hψ : ψ ∈ oddSlice x z) :
        ψ x = 1 ∧ ψ z = -1 :=
      ⟨(mem_filter.mp (mem_filter.mp hψ).1).2,(mem_filter.mp hψ).2⟩
    have he {ψ : AddChar G ℂ} (hψ : ψ ∈ oddSlice x z) :
        f ψ ∈ fiber x 1 ∧ f ψ z = 1 := by
      constructor
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        change (ψ - φ) x = 1
        rw [AddChar.sub_apply,AddChar.map_neg_eq_inv,(mem hψ).1,(mem hφ).1,inv_one,one_mul]
      · change (ψ - φ) z = 1
        rw [AddChar.sub_apply,AddChar.map_neg_eq_inv,(mem hψ).2,(mem hφ).2]
        norm_num
    have hd : Disjoint (oddSlice x z) ((oddSlice x z).image f) := by
      refine disjoint_left.mpr ?_
      intro ψ hψ h'
      obtain ⟨χ,hχ,rfl⟩ := mem_image.mp h'
      have := (mem hψ).2.symm.trans (he hχ).2
      norm_num at this
    have hu : oddSlice x z ∪ (oddSlice x z).image f ⊆ fiber x 1 := by
      intro ψ hψ
      rcases mem_union.mp hψ with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨χ,hχ,rfl⟩ := mem_image.mp h
        exact (he hχ).1
    have hc := card_le_card hu
    rw [card_union_of_disjoint hd,card_image_of_injective _ f.injective,← two_mul] at hc
    exact hc
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem odd_bound (x z : G) : 2 * (oddSlice x z).card ≤ allowance x z := by
  rw [allowance]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    have he : oddSlice x (k • x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ψ hψ
      have hz := (mem_filter.mp hψ).2
      have hx := (mem_filter.mp (mem_filter.mp hψ).1).2
      rw [AddChar.map_nsmul_eq_pow,hx,one_pow] at hz
      norm_num at hz
    simp [he]
  exact (doubling x z).trans ((Nat.le_div_iff_mul_le (addOrderOf_pos x)).mpr (fiber_one x).le)

end
end PhysicsLab.EMGeometry.OddSlices

-- UnitSieve
/-! The second exclusion test in the arithmetic sieve, with each
summand measured in twice the number of possible odd characters. -/
namespace PhysicsLab.EMGeometry.UnitSieve
open Factors ArithmeticOrder UnitKernel OddSlices Uncertainty Function Finset
open scoped Classical
noncomputable section

abbrev GroupAt (N : ℕ) := Additive (ZMod N)ˣ

def additive {M : ℕ} (φ : DirichletCharacter ℂ M) : AddChar (GroupAt M) ℂ where
  toFun x := φ (Additive.toMul x).val
  map_zero_eq_one' := map_one φ
  map_add_eq_mul' _ _ := map_mul φ _ _

variable {N : ℕ} [NeZero N]

def rest (i : Primes N) := N / i.val ^ N.factorization i.val

instance nonzeroRest (i : Primes N) : NeZero (rest i) :=
  ⟨(Nat.ordCompl_pos _ (NeZero.ne N)).ne'⟩

def base (i : Primes N) : GroupAt (rest i) :=
  Additive.ofMul (ZMod.unitOfCoprime i.val (Nat.coprime_ordCompl (prime i) (NeZero.ne N)))

def reduce (i : Primes N) : GroupAt N →+ GroupAt (rest i) where
  toFun x := Additive.ofMul (ZMod.unitsMap (Nat.ordCompl_dvd N i.val) (Additive.toMul x))
  map_zero' := congrArg Additive.ofMul (map_one (ZMod.unitsMap (Nat.ordCompl_dvd N i.val)))
  map_add' x y := congrArg Additive.ofMul (map_mul (ZMod.unitsMap (Nat.ordCompl_dvd N i.val))
    (Additive.toMul x) (Additive.toMul y))

def allowed (i : Primes N) := allowance (base i) (Additive.ofMul (-1))

def cover (i : Primes N) :=
  (oddSlice (base i) (Additive.ofMul (-1))).image fun ψ => ψ.compAddMonoidHom (reduce i)

theorem size (i : Primes N) : 2 * (cover i).card ≤ allowed i :=
  (Nat.mul_le_mul_left _ card_image_le).trans (odd_bound _ _)

theorem cost_formula (i : Primes N) :
    allowed i = if ∃ k : ℕ, (i.val : ZMod (rest i))^k = -1 then 0
      else (rest i).totient / addOrderOf (base i) := by
  have he (k : ℕ) : k • base i = Additive.ofMul (-1) ↔ (i.val:ZMod (rest i))^k = -1 := by
    rw [← Additive.toMul.injective.eq_iff,toMul_nsmul]
    have hcop : i.val.Coprime (rest i) := Nat.coprime_ordCompl (prime i) (NeZero.ne N)
    change (ZMod.unitOfCoprime i.val hcop) ^ k = (-1 : (ZMod (rest i))ˣ) ↔ _
    rw [← Units.val_inj,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_neg,Units.val_one]
  simp only [allowed,allowance,he,GroupAt,Fintype.card_additive,ZMod.card_units_eq_totient]

theorem covers (W : GroupAt N → ℂ)
    (ho : ∀ x, W (x+minus (AddEquiv.refl (GroupAt N))) = -W x)
    (h : UnitKernel.null W (AddEquiv.refl (GroupAt N))) :
    support (transform W) ⊆ ↑(univ.biUnion (cover (N := N))) := by
  intro χ hχ
  obtain ⟨p,hp,φ,hp',hx⟩ := support_prime W _ ho h χ hχ
  let i : Primes N := ⟨p,hp⟩
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨additive φ,?_,?_⟩⟩
  · have hs := odd_support W _ ho χ hχ
    have hsign : χ (minus (AddEquiv.refl (GroupAt N))) = -1 := by
      rw [← lift_apply χ (AddEquiv.refl (GroupAt N)),minus_residue]
      exact hs
    rw [hx,minus_residue] at hsign
    have hneg : (ZMod.cast (-1 : ZMod N) : ZMod (N / p^N.factorization p)) = -1 := by
      change ZMod.castHom (Nat.ordCompl_dvd N p) _ (-1) = _
      rw [map_neg,map_one]
    rw [hneg] at hsign
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change φ (ZMod.unitOfCoprime i.val (Nat.coprime_ordCompl (prime i) (NeZero.ne N))).val = 1
      rw [ZMod.coe_unitOfCoprime]
      exact hp'
    · exact hsign
  · apply AddChar.ext
    intro x
    rw [hx x]
    change φ (ZMod.unitsMap (Nat.ordCompl_dvd N p) (Additive.toMul x)).val = _
    rw [ZMod.unitsMap_val]
    rfl

theorem necessary (n : ℕ) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ n) (hne : W ≠ 0) :
    2*N.totient ≤ n * ∑ i : Primes N, allowed i := by
  obtain ⟨V,hv,ho,hz,hsz⟩ := pull (AddEquiv.refl (GroupAt N)) W hw h hne
  have hg : N.totient ≤ n * (support (transform V)).ncard := by
    have hu := support_product V hv
    have hcard : Fintype.card (GroupAt N) = N.totient := (Fintype.card_additive _).trans
      (ZMod.card_units_eq_totient N)
    rw [hcard] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (hsz.trans_le hs))
  have hc := Set.ncard_le_ncard (covers V ho hz)
  rw [Set.ncard_coe_finset] at hc
  have hb := Nat.mul_le_mul_left 2 (hc.trans card_biUnion_le)
  rw [Finset.mul_sum] at hb
  have hd := hb.trans (sum_le_sum fun i _ => size i)
  exact (Nat.mul_le_mul_left 2 hg).trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hd)

theorem joint_test (n : ℕ) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ n) (hne : W ≠ 0) :
    candidate N n ∧ 2*N.totient ≤ n * ∑ i : Primes N, allowed i :=
  ⟨ArithmeticOrder.bound n W hw h hs hne,necessary n W hw h hs hne⟩

end
end PhysicsLab.EMGeometry.UnitSieve

-- Five
/-! A short list of multiples covering every modulus in the small
support ranges. The same list covers odd support 16 and even support 8. -/
namespace PhysicsLab.EMGeometry.Five
open Factors ArithmeticOrder UnitSieve FactorSize Function Finset
open scoped Classical
noncomputable section

def covered (N : ℕ) : Prop :=
  ∃ r ∈ ([11,31,41,127,1093] : List ℕ), N ∣ 24504480*r

theorem small_divisor (v : ℕ) (hv : 0 < v) (hu : v ≤ 32) (ht : v.totient ≤ 16) :
    v ∣ 24504480 := by
  interval_cases v <;> first | decide | (exfalso; revert ht; decide)

theorem short_power (p k : ℕ) (hp : Nat.Prime p) (hu : p ≤ 17) (hk : 0 < k)
    (hb : k ≤ 8) (he : k*(p-1) ≤ 16) : covered (p^k - 1) := by
  interval_cases p <;> try (exfalso; revert hp; decide)
  all_goals interval_cases k <;> first
    | (exfalso; revert he; decide)
    | exact ⟨11,by decide,by decide⟩
    | exact ⟨31,by decide,by decide⟩
    | exact ⟨41,by decide,by decide⟩
    | exact ⟨127,by decide,by decide⟩
    | exact ⟨1093,by decide,by decide⟩

variable {N : ℕ}

theorem weighted (s : Finset (Primes N)) (t : Finset s) (i : s) (hi : i ∈ t)
    (n k : ℕ) (hk : k ≤ t.card * (n / ∏ j ∈ t, (power j.val).totient)) :
    k*(i.val.val-1) ≤ fee N*n := by
  let f : s → ℕ := fun j => (power j.val).totient
  let D := ∏ j ∈ t, f j
  have hc : t.card ≤ fee N * ∏ j ∈ t.erase i, f j := by
    have h := cost s (t.erase i)
    rw [total] at h
    exact le_trans (by rw [← card_erase_add_one hi]; exact Nat.lt_two_pow_self) h
  have hf : i.val.val - 1 ≤ f i := by
    have hp := prime i.val
    obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp i.val.property
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn hd).ne'
    dsimp [f,power]
    rw [ha,Nat.totient_prime_pow_succ hp]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow a _ hp.pos)
  have hx : t.card * (i.val.val-1) ≤ fee N * D := by
    have h := Nat.mul_le_mul hc hf
    rw [Nat.mul_assoc,prod_erase_mul _ _ hi] at h
    exact h
  calc
    _ ≤ t.card * (n / D) * (i.val.val-1) := Nat.mul_le_mul_right _ hk
    _ = t.card * (i.val.val-1) * (n / D) := by ring
    _ ≤ fee N * D * (n / D) := Nat.mul_le_mul_right _ hx
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

variable [NeZero N]

theorem covers_candidate (n : ℕ) (hn : fee N*n ≤ 16) (hc : candidate N n) :
    covered N := by
  obtain ⟨t,i,hi,k,hk,hb,hd⟩ := hc
  have hp := (Uniform.small_bound n i).1
  have he := Uniform.exponent _ t n k hb
  obtain ⟨r,hr,hdv⟩ := short_power _ k (prime i.val) (by omega) hk (by omega)
    ((weighted _ t i hi n k hb).trans hn)
  refine ⟨r,hr,?_⟩
  have hn' := Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N)
  conv_lhs => rw [hn']
  rw [← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact Nat.isCoprime_iff_coprime.mpr (Nat.pairwise_coprime_pow_primeFactors_factorization hab)
  intro a _
  rw [Int.natCast_dvd_natCast]
  change power a ∣ _
  by_cases ha : a ∈ small N n
  · have hs := (Uniform.small_bound n ⟨a,ha⟩).2
    have ht := (mem_filter.mp ha).2
    exact dvd_mul_of_dvd_left (small_divisor _ (Nat.pos_of_ne_zero (NeZero.ne _))
      (hs.trans (by omega)) (ht.trans hn)) _
  · exact dvd_trans (Finset.dvd_prod_of_mem (fun x : {j // j ∉ small N n} => power x.val)
      (mem_univ (⟨a,ha⟩ : {j // j ∉ small N n}))) (hd.trans hdv)

theorem five_test (n : ℕ) (hn : fee N*n ≤ 16) (W : (ZMod N)ˣ → ℂ)
    (hw : ∀ a, W (-a) = -W a) (h : tests W) (hs : (support W).ncard ≤ n) (hne : W ≠ 0) :
    covered N ∧ 2*N.totient ≤ n * ∑ i : Primes N, allowed i := by
  obtain ⟨hc,ht⟩ := joint_test n W hw h hs hne
  exact ⟨covers_candidate n hn hc,ht⟩

end
end PhysicsLab.EMGeometry.Five

-- OrderCost
/-!
A finite scan for the odd-character cost. The scan uses natural arithmetic
on residues only. It stops at either sign of one and is bounded by k steps.
The value zero marks a negative hit. A positive answer is a lower bound
on the order whenever there is no negative hit in the full subgroup.
-/

namespace PhysicsLab.EMGeometry.OrderCost

open Factors UnitSieve

/-- With current exponent j and residue x, inspect at most k powers. -/
def scan (M p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun j _ => j)
    (fun _ next j x =>
      if x = M-1 then 0 else if x = 1 then j else next (j+1) ((x*p)%M))

/-- Return 0 on a negative hit, the first positive hit, or k+1 at cutoff.
The negative check takes priority when the signs coincide. -/
def test (M p k : ℕ) : ℕ := scan M p k 1 (p%M)

/-- An integer upper bound in units of 1/scale. At a negative hit the
denominator vanishes, so natural division returns zero. -/
def bound (M p k scale φ : ℕ) : ℕ :=
  let d := φ * test M p k
  (scale + d - 1) / d

theorem scan_step (M p k j x : ℕ) :
    scan M p (k+1) j x =
      if x = M-1 then 0 else if x = 1 then j else scan M p k (j+1) ((x*p)%M) := by
  rfl

theorem negative_hit {M p j : ℕ} [NeZero M] (h : p^j % M = M-1) :
    (p : ZMod M)^j = -1 := by
  have hM : 1 ≤ M := NeZero.pos M
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_sub hM, ZMod.natCast_self,
    Nat.cast_one, zero_sub]

theorem scan_sound {M p t : ℕ} [NeZero M]
    (no : ¬ ∃ n : ℕ, (p : ZMod M)^n = -1) (hit : (p : ZMod M)^t = 1)
    (k j : ℕ) (hj : 0 < j) (ht : j ≤ t) :
    0 < scan M p k j (p^j%M) ∧ scan M p k j (p^j%M) ≤ t := by
  induction k generalizing j with
  | zero => exact ⟨hj, ht⟩
  | succ k ih =>
    have neg : p^j % M ≠ M-1 := fun eq => no ⟨j, negative_hit eq⟩
    rw [scan_step, if_neg neg]
    split
    next => exact ⟨hj,ht⟩
    next miss =>
      have hlt : j < t := by
        by_contra! h
        have htj : t = j := Nat.le_antisymm h ht
        have hm := Nat.mod_lt (p^j) (NeZero.pos M)
        have : Fact (1 < M) := ⟨by omega⟩
        subst t
        apply miss
        rw [← ZMod.val_natCast, Nat.cast_pow, hit, ZMod.val_one]
      rw [Nat.mod_mul_mod, ← pow_succ]
      exact ih (j+1) (by omega) hlt

theorem test_sound {M p t : ℕ} [NeZero M]
    (no : ¬ ∃ n : ℕ, (p : ZMod M)^n = -1)
    (ht : 0 < t) (hit : (p : ZMod M)^t = 1) (k : ℕ) :
    0 < test M p k ∧ test M p k ≤ t := by
  simpa only [test, pow_one] using scan_sound no hit k 1 (by decide) ht

variable {N : ℕ} [NeZero N]

theorem order_hit (i : Primes N) :
    (i.val : ZMod (rest i)) ^ addOrderOf (base i) = 1 := by
  have h := congrArg (fun x : GroupAt (rest i) => (Additive.toMul x).val)
    (addOrderOf_nsmul_eq_zero (base i))
  rw [toMul_nsmul, Units.val_pow_eq_pow_val] at h
  have hc : i.val.Coprime (rest i) := Nat.coprime_ordCompl (prime i) (NeZero.ne N)
  change (ZMod.unitOfCoprime i.val hc).val ^ addOrderOf (base i) = 1 at h
  rwa [ZMod.coe_unitOfCoprime] at h

theorem zero (i : Primes N) (k : ℕ) (h : test (rest i) i.val k = 0) :
    allowed i = 0 := by
  rw [cost_formula]
  split
  next => rfl
  next no =>
    have pos := (test_sound no (addOrderOf_pos (base i)) (order_hit i) k).1
    exact absurd h pos.ne'

theorem totient_factor (i : Primes N) :
    N.totient = (power i).totient * (rest i).totient := by
  have hc : (power i).Coprime (rest i) :=
    (Nat.coprime_ordCompl (prime i) (NeZero.ne N)).pow_left _
  have h : power i * rest i = N := Nat.ordProj_mul_ordCompl_eq_self N i.val
  rw [← Nat.totient_mul hc, h]

theorem cost (i : Primes N) (k : ℕ) :
    allowed i * ((power i).totient * test (rest i) i.val k) ≤ N.totient := by
  rw [cost_formula]
  split
  next => simp
  next no =>
    have low := (test_sound no (addOrderOf_pos (base i)) (order_hit i) k).2
    rw [totient_factor i, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ low).trans (Nat.div_mul_le_self _ _))

theorem ceil_upper (a b : ℕ) (hb : 0 < b) :
    a ≤ b * ((a+b-1)/b) := by
  have decomposition := Nat.div_add_mod (a+b-1) b
  have small := Nat.mod_lt (a+b-1) hb
  omega

theorem scaled (i : Primes N) (k scale : ℕ) :
    allowed i * scale ≤
      N.totient * bound (rest i) i.val k scale (i.val ^ N.factorization i.val).totient := by
  by_cases hz : test (rest i) i.val k = 0
  · rw [zero i k hz, zero_mul]
    exact Nat.zero_le _
  have hp : 0 < (power i).totient := Nat.totient_pos.mpr (NeZero.pos (power i))
  have hd := Nat.mul_pos hp (Nat.pos_of_ne_zero hz)
  refine (Nat.mul_le_mul_left _ (ceil_upper scale _ hd)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (cost i k)

end PhysicsLab.EMGeometry.OrderCost

-- Grid
/-! Evaluate only integer operations. The ten steps are enough for this grid.
The ceiling is taken before summing to retain a one-sided bound. -/
namespace PhysicsLab.EMGeometry.FiniteTest
open Factors ArithmeticOrder UnitSieve FactorSize Function Finset

def primes : List ℕ := [2,3,5,7,11,13,17,31,41,127,1093]

def exponent (N p : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j prev => if N % p^(j+1) = 0 then j+1 else prev)

def part (N p : ℕ) : ℕ :=
  if N%p = 0 then
    let e := exponent N p 5
    OrderCost.bound (N / p^e) p 10 65536 (p^(e-1)*(p-1))
  else 0

def score (N : ℕ) : ℕ := (primes.map (part N)).sum

def ok (N : ℕ) : Bool :=
  if N%2 = 0 then
    decide (score N < 16384) || [14,20,24,30,42,60,78,120].contains N
  else
    decide (score N < 8192) || (N==39) ||
    (decide (score N < 16384) && [21,55,195,273].contains N)

def grid : List (List ℕ) :=
  [[1,2,4,8,16,32],[1,3,9],[1,5],[1,7],[1,11],[1,13],[1,17],[1,11,31,41,127,1093]]

def verify : List (List ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    ok (fun l _ next n => l.all fun a => next (n*a))

set_option maxHeartbeats 8000000 in
theorem verified : verify grid 1 = true := by decide +kernel

end PhysicsLab.EMGeometry.FiniteTest

-- Enumeration
/-! The grid covers every divisor of the five multiples. The summation
over its eleven possible primes is an upper bound on the character count.
No evaluation of a noncomputable finite group is used in the search. -/
namespace PhysicsLab.EMGeometry.FiniteTest
open Factors ArithmeticOrder UnitSieve FactorSize Function Finset
set_option maxHeartbeats 1200000

theorem verify_step (l : List ℕ) (ls : List (List ℕ)) (n : ℕ) (h : verify (l::ls) n = true)
    (a : ℕ) (ha : a ∈ l) : verify ls (n*a) = true :=
  List.all_eq_true.mp (show (l.all fun x => verify ls (n*x)) = true from h) a ha

theorem verify_prime (p : ℕ) (hp : Nat.Prime p) (ls : List (List ℕ)) (n : ℕ)
    (h : verify ([1,p]::ls) n = true) (a : ℕ) (ha : a ∣ p) :
    verify ls (n*a) = true := by
  apply verify_step _ _ _ h
  simpa using (Nat.dvd_prime hp).mp ha

theorem grid_covers {N : ℕ} (h : Five.covered N) : ok N = true := by
  obtain ⟨r,hr,hd⟩ := h
  have hp : Nat.Prime r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [show 24504480*r = 32*(9*(5*(7*(11*(13*(17*r))))) ) by ring] at hd
  obtain ⟨a,N1,ha,h1,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨b,N2,hb,h2,rfl⟩ := Nat.dvd_mul.mp h1
  obtain ⟨c,N3,hc,h3,rfl⟩ := Nat.dvd_mul.mp h2
  obtain ⟨d,N4,hD,h4,rfl⟩ := Nat.dvd_mul.mp h3
  obtain ⟨e,N5,he,h5,rfl⟩ := Nat.dvd_mul.mp h4
  obtain ⟨f,N6,hf,h6,rfl⟩ := Nat.dvd_mul.mp h5
  obtain ⟨g,u,hg,hu,rfl⟩ := Nat.dvd_mul.mp h6
  have ha' : a ∈ [1,2,4,8,16,32] := by
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (m:=5) (by decide : Nat.Prime 2)).mp ha
    interval_cases i <;> decide
  have hb' : b ∈ [1,3,9] := by
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (m:=2) (by decide : Nat.Prime 3)).mp hb
    interval_cases i <;> decide
  have hu' : u ∈ [1,11,31,41,127,1093] :=
    by rcases (Nat.dvd_prime hp).mp hu with rfl|rfl
       · simp
       · exact List.mem_cons.mpr (Or.inr hr)
  have t1 := verify_step _ _ _ verified a ha'
  have t2 := verify_step _ _ _ t1 b hb'
  have t3 := verify_prime 5 (by decide) _ _ t2 c hc
  have t4 := verify_prime 7 (by decide) _ _ t3 d hD
  have t5 := verify_prime 11 (by decide) _ _ t4 e he
  have t6 := verify_prime 13 (by decide) _ _ t5 f hf
  have t7 := verify_prime 17 (by decide) _ _ t6 g hg
  have t8 := verify_step _ _ _ t7 u hu'
  simp only [one_mul,mul_assoc] at t8
  exact t8

theorem prime_table {N p : ℕ} (hc : Five.covered N) (hp : Nat.Prime p) (hd : p ∣ N) :
    p ∈ primes := by
  obtain ⟨r,hr,hrd⟩ := hc
  have h := hd.trans hrd
  have pr : Nat.Prime r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [show 24504480 = 2^5 * 3^2 * 5 * 7 * 11 * 13 * 17 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h)
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h)
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h
    subst p; decide
  · have := (Nat.prime_dvd_prime_iff_eq hp pr).mp h
    subst p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exponent_correct (N p : ℕ) (hn : N ≠ 0) (hp : Nat.Prime p) (k : ℕ) :
    exponent N p k = min k (N.factorization p) := by
  induction k with
  | zero => simp [exponent]
  | succ k ih =>
    change (if N % p^(k+1) = 0 then k+1 else exponent N p k) = _
    simp only [← Nat.dvd_iff_mod_eq_zero, hp.pow_dvd_iff_le_factorization hn, ih]
    split <;> omega

theorem small_exponent {N p : ℕ} (hc : Five.covered N) (hn : N ≠ 0)
    (hp : Nat.Prime p) (hd : p ∣ N) : N.factorization p ≤ 5 := by
  have ht := prime_table hc hp hd
  obtain ⟨r,hr,hrd⟩ := hc
  have check : [11,31,41,127,1093].all (fun a : ℕ =>
      primes.all fun b => decide (¬ b^6 ∣ 24504480*a)) = true := by decide
  have hh := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check r hr) p ht)
  by_contra! hh'
  exact hh (((hp.pow_dvd_iff_le_factorization hn).mpr hh').trans hrd)

variable {N : ℕ} [NeZero N]

theorem scaled_part (hc : Five.covered N) (i : Primes N) :
    allowed i * 65536 ≤ N.totient * part N i.val := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp i.property
  have he := small_exponent hc hn hp hd
  have hx := hp.factorization_pos_of_dvd hn hd
  have hu := OrderCost.scaled i 10 65536
  rw [part,if_pos (Nat.dvd_iff_mod_eq_zero.mp hd),exponent_correct N i.val hn hp,min_eq_right he]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  simp only [rest,hk,Nat.totient_prime_pow_succ hp] at hu
  simpa only [hk,Nat.succ_sub_one,Nat.add_sub_cancel] using hu

theorem score_bound (hc : Five.covered N) :
    (∑ i : Primes N, allowed i) * 65536 ≤ N.totient * score N := by
  have sub : N.primeFactors ⊆ primes.toFinset := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (prime_table hc h hd)
  rw [Finset.sum_mul]
  refine (sum_le_sum fun i _ => scaled_part hc i).trans ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  rw [score,← List.sum_toFinset _ (by decide : primes.Nodup),
    ← Finset.sum_subtype N.primeFactors (fun _ => Iff.rfl) (part N)]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem score_test (n : ℕ) (hn : fee N*n ≤ 16) (W : (ZMod N)ˣ → ℂ)
    (hw : ∀ a, W (-a) = -W a) (h : tests W) (hs : (support W).ncard ≤ n) (hne : W ≠ 0) :
    ok N = true ∧ 131072 ≤ n * score N := by
  obtain ⟨hc,ht⟩ := Five.five_test n hn W hw h hs hne
  refine ⟨grid_covers hc, Nat.le_of_mul_le_mul_left ?_ (Nat.totient_pos.mpr (NeZero.pos N))⟩
  calc
    _ = 2*N.totient * 65536 := by ring
    _ ≤ _ := Nat.mul_le_mul_right 65536 ht
    _ = n * ((∑ i : Primes N, allowed i) * 65536) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left n (score_bound hc)
    _ = _ := Nat.mul_left_comm _ _ _

theorem odd_cases (hn : ¬ 2 ∣ N) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ 16) (hne : W ≠ 0) :
    N ∈ [21,39,55,195,273] := by
  obtain ⟨ho,hv⟩ := score_test 16 (by simp [fee,hn]) W hw h hs hne
  simp only [ok, if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr hn), Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,Bool.and_eq_true,List.contains_iff_mem] at ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho ⊢
  omega

theorem only_39 (hn : ¬ 2 ∣ N) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ 8) (hne : W ≠ 0) : N = 39 := by
  obtain ⟨ho,hv⟩ := score_test 8 (by simp [fee,hn]) W hw h hs hne
  simp only [ok, if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr hn), Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,Bool.and_eq_true] at ho
  omega

theorem even_cases (hn : 2 ∣ N) (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a)
    (h : tests W) (hs : (support W).ncard ≤ 8) (hne : W ≠ 0) :
    N ∈ [14,20,24,30,42,60,78,120] := by
  obtain ⟨ho,hv⟩ := score_test 8 (by simp [fee,hn]) W hw h hs hne
  simp only [ok, if_pos (Nat.dvd_iff_mod_eq_zero.mp hn), Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at ho
  exact ho.resolve_left (by omega)

end PhysicsLab.EMGeometry.FiniteTest

-- DualBound
/-!
Integer certificates for a lower bound on the support of an odd null weight.
A bounded residual supplies a pointwise estimate at the identity. Translation
moves that estimate to every coordinate, so testing a maximal coordinate
gives the support bound for arbitrary complex weights.
-/

namespace PhysicsLab.EMGeometry.DualBound

open ArithmeticOrder Bernoulli Uncertainty

variable {N : ℕ} [NeZero N]

/-- The integer matrix entry is the periodic sawtooth times 2N. -/
def entry (x : (ZMod N)ˣ) : ℤ := 2 * (x.val.val : ℤ) - (N : ℤ)

/-- Difference from the scaled odd point mass on the pair 1 and -1. -/
def residual (c : (ZMod N)ˣ → ℤ) (D k : ℕ) (a : (ZMod N)ˣ) : ℤ :=
  (∑ m, c m * entry (a*m)) -
    (D : ℤ) * k * ((if a = 1 then 1 else 0) - (if a = -1 then 1 else 0))

def Certificate (c : (ZMod N)ˣ → ℤ) (D k : ℕ) : Prop :=
  ∀ a, (residual c D k a).natAbs ≤ D

theorem entry_eq (hN : 1 < N) (x : (ZMod N)ˣ) :
    (entry x : ℂ) = 2 * (N : ℂ) * saw x.val := by
  have : Fact (1 < N) := ⟨hN⟩
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [entry, saw, if_neg x.ne_zero]
  push_cast
  field_simp

theorem entry_test (hN : 1 < N) (W : (ZMod N)ˣ → ℂ) (h : tests W)
    (m : (ZMod N)ˣ) : ∑ a, W a * (entry (a*m) : ℂ) = 0 := by
  calc
    _ = 2 * (N : ℂ) * ∑ a, W a * saw (a.val * m.val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [entry_eq hN, Units.val_mul, mul_left_comm]
    _ = 0 := by rw [h m, mul_zero]

theorem rows_vanish (hN : 1 < N) (c : (ZMod N)ˣ → ℤ)
    (W : (ZMod N)ˣ → ℂ) (h : tests W) :
    ∑ a, W a * (∑ m, (c m : ℂ) * (entry (a*m) : ℂ)) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  have e := congrArg (fun z : ℂ => (c m : ℂ) * z) (entry_test hN W h m)
  rw [Finset.mul_sum, mul_zero] at e
  exact Eq.trans (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _) e

theorem pairing (c : (ZMod N)ˣ → ℤ) (D k : ℕ) (hN : 1 < N)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a) (h : tests W) :
    ∑ a, W a * (residual c D k a : ℂ) = -((D : ℂ) * (↑(2*k : ℕ) : ℂ) * W 1) := by
  simp only [residual, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    apply_ite Int.cast, Int.cast_one, Int.cast_zero, mul_sub, Finset.sum_sub_distrib]
  rw [rows_vanish hN c W h]
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', hw]
  push_cast
  ring

theorem certificate_norm (c : (ZMod N)ˣ → ℤ) (D k : ℕ) (hc : Certificate c D k)
    (a : (ZMod N)ˣ) : ‖(residual c D k a : ℂ)‖ ≤ (D : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr (hc a)

theorem identity_bound (c : (ZMod N)ˣ → ℤ) (D k : ℕ)
    (hN : 1 < N) (hD : 0 < D) (hc : Certificate c D k)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a) (h : tests W) :
    (↑(2*k : ℕ) : ℝ) * ‖W 1‖ ≤ ∑ a, ‖W a‖ := by
  have hsum : ‖∑ a, W a * (residual c D k a : ℂ)‖ ≤ ∑ a, ‖W a‖ * (D : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro a _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (certificate_norm c D k hc a) (norm_nonneg _)
  rw [pairing c D k hN W hw h, norm_neg, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, mul_assoc, ← Finset.sum_mul,
    mul_comm _ (D:ℝ)] at hsum
  exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hD)

theorem translate_test (W : (ZMod N)ˣ → ℂ) (h : tests W) (x : (ZMod N)ˣ) :
    tests (fun a => W (x*a)) := by
  intro m
  have e := h (x⁻¹*m)
  rw [← Equiv.sum_comp (Equiv.mulLeft x)
    (fun a => W a * saw (a.val * (x⁻¹*m).val))] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro a _
  change W (x*a) * saw (a.val * m.val) = W (x*a) * saw ((x*a).val * (x⁻¹*m).val)
  rw [← Units.val_mul, ← Units.val_mul, mul_comm x a, mul_assoc, mul_inv_cancel_left]

/-- Any coordinate bounds the total variation from below. -/
theorem pointwise (c : (ZMod N)ˣ → ℤ) (D k : ℕ)
    (hN : 1 < N) (hD : 0 < D) (hc : Certificate c D k)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a) (h : tests W)
    (x : (ZMod N)ˣ) : (↑(2*k : ℕ) : ℝ) * ‖W x‖ ≤ ∑ a, ‖W a‖ := by
  have bound := identity_bound c D k hN hD hc (fun a => W (x*a))
    (fun a => by rw [mul_neg, hw]) (translate_test W h x)
  rw [mul_one] at bound
  exact bound.trans_eq (Equiv.sum_comp (Equiv.mulLeft x) (fun a => ‖W a‖))

theorem lower (c : (ZMod N)ˣ → ℤ) (D k : ℕ)
    (hN : 1 < N) (hD : 0 < D) (hc : Certificate c D k)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a) (h : tests W)
    (hne : W ≠ 0) : 2*k ≤ (Function.support W).ncard := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun a => ‖W a‖) Finset.univ_nonempty
  have hmax (a) : ‖W a‖ ≤ ‖W x‖ := hx a (Finset.mem_univ _)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ‖W x‖ := (norm_pos_iff.mpr hy).trans_le (hmax y)
  have both := (pointwise c D k hN hD hc W hw h x).trans (sum_support_bound W _ hmax)
  exact Nat.cast_le.mp (le_of_mul_le_mul_right both hpos)

end PhysicsLab.EMGeometry.DualBound

-- DualCheck
/-! Verify an integer linear combination of Bernoulli rows using just
natural residues. Repeated multipliers add their coefficients. -/
namespace PhysicsLab.EMGeometry.DualCheck
open DualBound ArithmeticOrder

abbrev Rows := List (ℕ × ℤ)

def value (N x : ℕ) (L : Rows) : ℤ :=
  (L.map fun r => r.2 * (2*((x*r.1%N : ℕ) : ℤ) - (N : ℤ))).sum

def diff (N D k x : ℕ) (L : Rows) : ℤ :=
  value N x L - (D : ℤ) * k * ((if x = 1 then 1 else 0) - (if x = N-1 then 1 else 0))

def check (N D k : ℕ) (L : Rows) : Bool :=
  (L.all fun r => decide (r.1.gcd N = 1)) &&
  (List.range N).all fun x =>
    if x.gcd N = 1 then decide ((diff N D k x L).natAbs ≤ D) else true

variable {N : ℕ} [NeZero N]

def induced (L : Rows) (u : (ZMod N)ˣ) : ℤ :=
  (L.map fun r => if u.val = (r.1 : ZMod N) then r.2 else 0).sum

theorem row (a : (ZMod N)ˣ) (m : ℕ) (z : ℤ) (hm : m.Coprime N) :
    (∑ u : (ZMod N)ˣ, (if u.val = (m : ZMod N) then z else 0) * entry (a*u)) =
      z * (2*((a.val.val*m%N : ℕ) : ℤ) - (N : ℤ)) := by
  have hu (u : (ZMod N)ˣ) : u.val = (m : ZMod N) ↔ u = ZMod.unitOfCoprime m hm := by
    rw [← Units.val_inj,ZMod.coe_unitOfCoprime]
  simp only [hu,ite_mul,zero_mul,Fintype.sum_ite_eq',entry,Units.val_mul,
    ZMod.coe_unitOfCoprime,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]

theorem combination (L : Rows) (a : (ZMod N)ˣ)
    (hl : ∀ r ∈ L, Nat.Coprime r.1 N) :
    (∑ u, induced L u * entry (a*u)) = value N a.val.val L := by
  induction L with
  | nil => simp [induced,value]
  | cons r l ih =>
    rw [List.forall_mem_cons] at hl
    have he (u : (ZMod N)ˣ) : induced (r::l) u =
        (if u.val = (r.1 : ZMod N) then r.2 else 0) + induced l u := by
      simp only [induced,List.map_cons,List.sum_cons]
    simp only [he,add_mul,Finset.sum_add_distrib,row a r.1 r.2 hl.1,ih hl.2,
      value,List.map_cons,List.sum_cons]

theorem diff_eq (L : Rows) (a : (ZMod N)ˣ) (D k : ℕ) (hn : 1 < N)
    (hl : ∀ r ∈ L, Nat.Coprime r.1 N) :
    residual (induced L) D k a = diff N D k a.val.val L := by
  have : Fact (1 < N) := ⟨hn⟩
  have hx (u : (ZMod N)ˣ) : a = u ↔ a.val.val = u.val.val :=
    ⟨fun h => by rw [h],fun h => Units.ext (ZMod.val_injective N h)⟩
  have h1 : (1 : ZMod N).val = 1 := ZMod.val_one N
  have hm : (-1 : ZMod N).val = N-1 := by
    rw [ZMod.val_neg_of_ne_zero,h1]
  simp only [DualBound.residual,combination L a hl,diff,hx,Units.val_neg,Units.val_one,h1,hm]

theorem sound (D k : ℕ) (L : Rows) (hn : 1 < N) (hc : check N D k L = true) :
    Certificate (induced (N := N) L) D k := by
  intro a
  rw [check,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at hc
  have hl : ∀ r ∈ L, Nat.Coprime r.1 N := fun r hr =>
    Nat.coprime_iff_gcd_eq_one.mpr (of_decide_eq_true (hc.1 r hr))
  have he := hc.2 a.val.val (List.mem_range.mpr (ZMod.val_lt a.val))
  rw [if_pos (ZMod.val_coe_unit_coprime a).gcd_eq_one] at he
  rw [diff_eq L a D k hn hl]
  exact of_decide_eq_true he

theorem separation (D k : ℕ) (L : Rows) (hn : 1 < N) (hd : 0 < D)
    (hc : check N D k L = true) (W : (ZMod N)ˣ → ℂ)
    (hw : ∀ a, W (-a) = -W a) (h : tests W) (hne : W ≠ 0) :
    2*k ≤ (Function.support W).ncard :=
  lower _ D k hn hd (sound D k L hn hc) W hw h hne

end PhysicsLab.EMGeometry.DualCheck

-- NullWitness
/-!
Explicit odd null weights from small lists of positive residues.
An integer balance check on the list proves its counting measure has
zero centered first moment against every unit multiplier. Subtracting
its image under negation gives the odd witness. Repeated entries are
permitted, and the support bound does not assume independence of rows.
-/

namespace PhysicsLab.EMGeometry.NullWitness

open ArithmeticOrder Bernoulli DualBound

def total (N m : ℕ) (L : List ℕ) := (L.map (fun x => (x*m)%N)).sum

def check (N d : ℕ) (L : List ℕ) : Bool :=
  decide (1 < N) && decide (2 * L.length ≤ d) &&
  L.all (fun x => decide (x < N) && decide (x.gcd N = 1)) &&
  L.any (fun x => decide (N-x ∉ L)) &&
  (List.range N).all (fun m =>
    decide (m.gcd N ≠ 1) || decide (2 * total N m L = N * L.length))

noncomputable section

variable {N : ℕ} [NeZero N]

def raw (L : List ℕ) (a : (ZMod N)ˣ) : ℂ := L.count a.val.val
def weight (L : List ℕ) (a : (ZMod N)ˣ) : ℂ := raw L a - raw L (-a)

theorem raw_size (L : List ℕ) (e : (ZMod N)ˣ → (ZMod N)ˣ) (he : Function.Injective e) :
    (Function.support (fun a => raw L (e a))).ncard ≤ L.length := by
  have inj : Function.Injective (fun a => (e a).val.val) :=
    (ZMod.val_injective N).comp (Units.val_injective.comp he)
  have bound : (Function.support (fun a => raw L (e a))).ncard ≤
      (↑L.toFinset : Set ℕ).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun a => (e a).val.val) _ inj.injOn
    intro a ha
    apply List.mem_toFinset.mpr
    by_contra bad
    apply ha
    change raw L (e a) = 0
    rw [raw, List.count_eq_zero.mpr bad, Nat.cast_zero]
  rw [Set.ncard_coe_finset] at bound
  exact bound.trans L.toFinset_card_le

theorem support_size (L : List ℕ) :
    (Function.support (weight (N := N) L)).ncard ≤ 2 * L.length := by
  rw [two_mul]
  exact (Set.ncard_le_ncard (Function.support_sub (raw (N := N) L)
    (fun a => raw L (-a)))).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (raw_size L id Function.injective_id)
        (raw_size L Neg.neg neg_injective)))

omit [NeZero N] in
theorem odd (L : List ℕ) (a : (ZMod N)ˣ) :
    weight L (-a) = -weight L a := by
  rw [weight, weight, neg_neg, neg_sub]

theorem nonzero (L : List ℕ) (hN : 1 < N)
    (units : ∀ x ∈ L, x < N ∧ x.gcd N = 1)
    (first : ∃ x ∈ L, N-x ∉ L) : weight (N := N) L ≠ 0 := by
  obtain ⟨x, hx, absent⟩ := first
  obtain ⟨lt, cop⟩ := units x hx
  let a := ZMod.unitOfCoprime x (Nat.coprime_iff_gcd_eq_one.mpr cop)
  have ha : a.val.val = x := by
    rw [show a.val = (x : ZMod N) from ZMod.coe_unitOfCoprime _ _, ZMod.val_natCast_of_lt lt]
  have : Fact (1 < N) := ⟨hN⟩
  have : NeZero a.val := ⟨a.ne_zero⟩
  intro h
  have z : weight L a = 0 := congrFun h a
  rw [weight, raw, raw, Units.val_neg, ZMod.val_neg_of_ne_zero, ha,
      List.count_eq_zero.mpr absent, Nat.cast_zero, sub_zero] at z
  exact (Nat.cast_ne_zero.mpr (List.count_pos_iff.mpr hx).ne') z

theorem raw_row (m : (ZMod N)ˣ) (L : List ℕ)
    (units : ∀ x ∈ L, x < N ∧ x.gcd N = 1) :
    ∑ a, raw L a * (entry (a*m) : ℂ) =
      2 * (total N m.val.val L : ℂ) - (N : ℂ) * L.length := by
  induction L with
  | nil => simp [raw, total]
  | cons x xs ih =>
    obtain ⟨lt, cop⟩ := units x (by simp)
    let u := ZMod.unitOfCoprime x (Nat.coprime_iff_gcd_eq_one.mpr cop)
    have hu : u.val.val = x := by
      rw [show u.val = (x : ZMod N) from ZMod.coe_unitOfCoprime _ _, ZMod.val_natCast_of_lt lt]
    have split (a : (ZMod N)ˣ) :
        raw (x :: xs) a = raw xs a + if a = u then 1 else 0 := by
      have eq : x = a.val.val ↔ a = u := by
        rw [← hu, (ZMod.val_injective N).eq_iff, Units.val_inj, eq_comm]
      simp [raw, List.count_cons, eq]
    have prev := ih (fun y hy => units y (List.mem_cons_of_mem _ hy))
    simp only [split, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Fintype.sum_ite_eq', prev, List.length_cons]
    rw [show total N m.val.val (x :: xs) = (x*m.val.val)%N + total N m.val.val xs by
      simp [total], entry, Units.val_mul, ZMod.val_mul, hu]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    ring

theorem raw_test (L : List ℕ) (hN : 1 < N)
    (units : ∀ x ∈ L, x < N ∧ x.gcd N = 1)
    (balance : ∀ m < N, m.gcd N ≠ 1 ∨ 2 * total N m L = N * L.length) :
    tests (raw (N := N) L) := by
  intro m
  have cop : m.val.val.Coprime N :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact m.isUnit)
  have eq := (balance m.val.val m.val.val_lt).resolve_left
    (not_not.mpr (Nat.coprime_iff_gcd_eq_one.mp cop))
  have eqC : 2 * (total N m.val.val L : ℂ) = (N : ℂ) * L.length := by exact_mod_cast eq
  have row := raw_row m L units
  rw [eqC, sub_self] at row
  have hn : (2 : ℂ) * N ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  apply (mul_eq_zero.mp _).resolve_left hn
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) row
  intro a _
  rw [entry_eq hN, Units.val_mul, mul_left_comm]

theorem weight_test (L : List ℕ) (h : tests (raw (N := N) L)) :
    tests (weight (N := N) L) := by
  intro m
  have flip := Equiv.sum_comp (Equiv.neg (ZMod N)ˣ)
    (fun a => raw L a * saw (a.val * (-m).val))
  simp only [Equiv.neg_apply, Units.val_neg, neg_mul_neg] at flip
  simp only [weight, sub_mul, Finset.sum_sub_distrib]
  rw [flip, h m, ← Units.val_neg, h (-m), sub_zero]

theorem sound (d : ℕ) (L : List ℕ) (cert : check N d L = true) :
    ∃ W : (ZMod N)ˣ → ℂ, (∀ a, W (-a) = -W a) ∧ tests W ∧
      W ≠ 0 ∧ (Function.support W).ncard ≤ d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true, List.mem_range] at cert
  obtain ⟨⟨⟨⟨hN, hd⟩, units⟩, first⟩, balance⟩ := cert
  exact ⟨weight L, odd L, weight_test L (raw_test L hN units balance),
    nonzero L hN units first, (support_size L).trans hd⟩


/-- The positive coordinates of the sparse odd kernel witnesses. -/
def data : List ((ℕ × ℕ) × List ℕ) := [
  ((14, 6), [1, 11, 9]),
  ((20, 8), [1, 17, 13, 9]),
  ((21, 12), [1, 19, 4, 16, 13, 10]),
  ((24, 8), [1, 19, 17, 11]),
  ((30, 8), [1, 23, 19, 17]),
  ((39, 12), [4, 31, 10, 28, 25, 19]),
  ((42, 6), [11, 29, 23]),
  ((55, 20), [4, 49, 47, 9, 12, 42, 14, 37, 34, 27]),
  ((60, 8), [13, 41, 37, 29]),
  ((78, 6), [25, 49, 43]),
  ((120, 8), [31, 79, 77, 53]),
  ((195, 24), [8, 11, 176, 167, 164, 47, 137, 59, 128, 86, 89, 98]),
  ((273, 24), [16, 22, 250, 248, 235, 230, 53, 68, 107, 113, 157, 139])]

def cases : List (ℕ × ℕ) := data.map Prod.fst

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem all_checked : data.all (fun w => check w.1.1 w.1.2 w.2) = true := by
  decide +kernel

/-- Attainability at all thirteen listed moduli, independent of the lower bound. -/
theorem upper (N d : ℕ) [NeZero N] (h : (N,d) ∈ cases) :
    ∃ W : (ZMod N)ˣ → ℂ, (∀ a, W (-a) = -W a) ∧ tests W ∧
      W ≠ 0 ∧ (Function.support W).ncard ≤ d := by
  obtain ⟨⟨⟨n,j⟩,L⟩, mem, eq⟩ := List.mem_map.mp h
  change (n,j) = (N,d) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact sound _ L (List.all_eq_true.mp all_checked _ mem)

end
end PhysicsLab.EMGeometry.NullWitness

-- DualRows
/-! A dual witness at each modulus retained by the order sieve.
Only the integer data below enters the kernel comparison. -/
namespace PhysicsLab.EMGeometry.DualRows
open ArithmeticOrder DualCheck

def data : List ((ℕ × ℕ) × ℕ × Rows) := [
  ((14,6),28,[(1,-4),(3,-1)]),
  ((20,8),10,[(1,-2),(7,1)]),
  ((21,12),7,[(1,-1),(5,-1),(8,-1)]),
  ((24,8),24,[(1,-5),(5,2),(7,1)]),
  ((30,8),60,[(1,-5),(7,-2),(11,-1)]),
  ((39,12),39,[(1,-2),(2,2),(4,-2),(5,1),(7,-3),(8,-1),(10,-1),(11,-2),(16,-1)]),
  ((42,6),84,[(1,-3),(5,-2),(13,1)]),
  ((55,20),55,[(1,-2),(2,-2),(3,1),(4,3),(6,-3),(7,-4),(8,-1),(9,3),(12,-1),(13,-3),(14,3),(16,-3),(17,-3),(18,-2),(19,-1),(21,-3),(24,1)]),
  ((60,8),60,[(1,-4),(7,-1),(11,2),(19,1)]),
  ((78,6),156,[(1,-3),(5,1),(7,-2),(19,-1),(25,2),(29,-2)]),
  ((120,8),120,[(1,-1),(7,-1),(11,-1),(41,-1)]),
  ((195,24),20280,[(1,-97),(2,-38),(4,-288),(7,98),(8,40),(11,76),(14,-17),(16,68),(17,147),(19,7),(22,-277),(23,-106),(28,-94),(29,-102),(31,-143),(32,-228),(34,-97),(37,-74),(38,76),(41,32),(43,-227),(44,-25),(46,131),(47,-6),(49,-90),(53,-74),(56,268),(58,78),(59,-97),(61,-286),(62,-66),(64,-21),(67,-242),(68,-12),(71,-221),(73,-98),(74,166),(76,-56),(77,54),(79,-111),(82,-305),(86,73)]),
  ((273,24),15299015004,[(1,-80686611),(2,47193185),(4,-58167673),(5,35326706),(8,1633392),(10,1870676),(11,42431575),(16,-56301600),(17,-2931502),(19,-103147101),(20,-38355063),(22,-27805284),(23,26646780),(25,-10439562),(29,-61907985),(31,-28453510),(32,52059795),(34,93924729),(37,-62227163),(38,38211571),(40,-49960594),(41,-2642317),(43,3019075),(44,48960023),(46,-64727475),(47,-32856679),(50,-80764051),(53,-27160089),(55,47956058),(58,-89306019),(59,-5277744),(61,-96760893),(62,-27651005),(64,57720876),(67,-99936310),(68,-5932039),(71,-69117928),(73,-47537145),(74,44254771),(76,3607954),(79,-12161215),(80,-32556443),(82,7097184),(83,-120927339),(85,-5415500),(86,-4921606),(88,8119871),(89,-19652688),(92,-98903148),(94,-52461127),(95,-20425828),(97,42339705),(100,-75807579),(101,5133286),(103,-75820887),(106,47551234),(107,-19693093),(109,-2091295),(110,-24032340),(113,-77749153),(115,41561132),(116,53641414),(118,-54435717)])]

def valid (n d D : ℕ) (L : Rows) : Bool :=
  decide (1 < n) && decide (0 < D) && decide (2*(d/2) = d) && check n D (d/2) L

theorem paired : data.map Prod.fst = NullWitness.cases := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem all_checked : data.all (fun w => valid w.1.1 w.1.2 w.2.1 w.2.2) = true := by
  decide +kernel

theorem lower (N d : ℕ) [NeZero N] (h : (N,d) ∈ NullWitness.cases)
    (W : (ZMod N)ˣ → ℂ) (hw : ∀ a, W (-a) = -W a) (ht : tests W) (hne : W ≠ 0) :
    d ≤ (Function.support W).ncard := by
  rw [← paired] at h
  obtain ⟨⟨⟨n,j⟩,D,L⟩, mem, eq⟩ := List.mem_map.mp h
  change (n,j) = (N,d) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have hd : valid n j D L = true := List.all_eq_true.mp all_checked _ mem
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hn,hD⟩,hj⟩,hcheck⟩ := hd
  exact hj ▸ separation D (j/2) L hn hD hcheck W hw ht hne

end PhysicsLab.EMGeometry.DualRows

-- Separation
/-! Exact classification on the entire range of the finite sieve.
The matching lower and upper bounds also apply at the larger distances
of 55, 195 and 273. -/
namespace PhysicsLab.EMGeometry.Separation
open ArithmeticOrder Bernoulli Function FactorSize NullWitness FiniteTest

def admits (N n : ℕ) [NeZero N] : Prop :=
  ∃ W : (ZMod N)ˣ → ℂ, (∀ a, W (-a) = -W a) ∧ tests W ∧
    W ≠ 0 ∧ (support W).ncard ≤ n

theorem sharp (N d : ℕ) [NeZero N] (hd : (N,d) ∈ cases) :
    IsLeast {n | admits N n} d := by
  refine ⟨upper N d hd,?_⟩
  rintro n ⟨W,hw,h,hn,hs⟩
  exact (DualRows.lower N d hd W hw h hn).trans hs

theorem eligible {N n : ℕ} [NeZero N] (hs : fee N * n ≤ 16) (ha : admits N n) :
    ∃ d, (N,d) ∈ cases := by
  obtain ⟨W,hw,h,hne,hc⟩ := ha
  unfold fee at hs
  by_cases hn : 2 ∣ N
  · rw [if_pos hn] at hs
    have ht := even_cases hn W hw h (hc.trans (by omega)) hne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨6,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨8,by decide⟩
  · rw [if_neg hn] at hs
    have ht := odd_cases hn W hw h (hc.trans (by omega)) hne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact ⟨12,by decide⟩
    · exact ⟨12,by decide⟩
    · exact ⟨20,by decide⟩
    · exact ⟨24,by decide⟩
    · exact ⟨24,by decide⟩

theorem classify (N n : ℕ) [NeZero N] (hs : fee N * n ≤ 16) :
    admits N n ↔ ∃ d ≤ n, (N,d) ∈ cases := by
  constructor
  · intro ha
    obtain ⟨d,hd⟩ := eligible hs ha
    exact ⟨d,(sharp N d hd).2 ha,hd⟩
  · rintro ⟨d,hle,hd⟩
    obtain ⟨W,hw,h,hne,hc⟩ := upper N d hd
    exact ⟨W,hw,h,hne,hc.trans hle⟩

theorem odd_iff (N n : ℕ) [NeZero N] (ho : ¬2 ∣ N) (hn : n ≤ 16) :
    admits N n ↔ 12 ≤ n ∧ (N = 21 ∨ N = 39) := by
  rw [classify N n (by simpa [fee,ho] using hn)]
  constructor
  · rintro ⟨d,hd,h⟩
    simp only [cases,data,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at h
    omega
  · rintro ⟨h,rfl|rfl⟩ <;> exact ⟨12,h,by decide⟩

theorem even_iff (N n : ℕ) [NeZero N] (he : 2 ∣ N) (hn : n ≤ 8) :
    admits N n ↔ (6 ≤ n ∧ N ∈ [14,42,78]) ∨ (8 ≤ n ∧ N ∈ [20,24,30,60,120]) := by
  rw [classify N n (by rw [fee,if_pos he]; omega)]
  constructor
  · rintro ⟨d,hd,h⟩
    simp only [cases,data,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at h ⊢
    omega
  · rintro (⟨h,hN⟩|⟨h,hN⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hN
      rcases hN with rfl|rfl|rfl <;> exact ⟨6,h,by decide⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hN
      rcases hN with rfl|rfl|rfl|rfl|rfl <;> exact ⟨8,h,by decide⟩

variable {N : ℕ} [NeZero N]

theorem even_of_tests (n : ℕ) (ha : ¬ admits N n) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ n) :
    ∀ a, W a = W (-a) := by
  let V := fun a => W a - W (-a)
  have ho (a) : V (-a) = -V a := by simp [V]
  have hv : tests V := by
    intro m
    simp only [V,sub_mul,Finset.sum_sub_distrib]
    have he := Equiv.sum_comp (Equiv.neg (ZMod N)ˣ)
      (fun a => W a * saw (a.val * (-m).val))
    simp only [Equiv.neg_apply,Units.val_neg,neg_mul_neg] at he
    rw [he,h m,← Units.val_neg,h (-m),sub_zero]
  have hz : V = 0 := by_contra fun ne => ha ⟨V,ho,hv,ne,hs⟩
  exact fun a => sub_eq_zero.mp (congrFun hz a)

theorem sixteen (ho : ¬2 ∣ N) (hx : N ≠ 21) (hy : N ≠ 39) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ 16) :
    ∀ a, W a = W (-a) :=
  even_of_tests 16 (by rw [odd_iff N 16 ho le_rfl]; omega) W h hs

theorem eight (hx : N ∉ [14,20,24,30,42,60,78,120]) (W : (ZMod N)ˣ → ℂ)
    (h : tests W) (hs : (support (fun a => W a - W (-a))).ncard ≤ 8) :
    ∀ a, W a = W (-a) := by
  apply even_of_tests 8 _ W h hs
  by_cases hN : 2 ∣ N
  · rw [even_iff N 8 hN le_rfl]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    omega
  rw [odd_iff N 8 hN (by decide)]
  omega

/-- A positive list of units, balanced after every unit dilation, with at
least one residue whose opposite is absent. Multiplicities are allowed. -/
def balanced (N : ℕ) (L : List ℕ) : Prop :=
  1 < N ∧ (∀ x ∈ L, x < N ∧ x.gcd N = 1) ∧ (∃ x ∈ L, N-x ∉ L) ∧
  ∀ m < N, m.gcd N ≠ 1 ∨ 2 * total N m L = N * L.length

theorem balanced_minimum (d : ℕ) (hd : (N,d) ∈ cases) :
    IsLeast {s | ∃ L, balanced N L ∧ s = 2 * L.length} d := by
  have hl (L : List ℕ) (h : balanced N L) : d ≤ 2 * L.length := by
    obtain ⟨hn,units,ha,hb⟩ := h
    exact (DualRows.lower N d hd (weight L) (odd L)
      (weight_test L (raw_test L hn units hb)) (nonzero L hn units ha)).trans (support_size L)
  refine ⟨?_,?_⟩
  · obtain ⟨⟨⟨n,j⟩,L⟩,mem,eq⟩ := List.mem_map.mp hd
    change (n,j) = (N,d) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have cert : NullWitness.check n j L = true := List.all_eq_true.mp NullWitness.all_checked _ mem
    simp only [NullWitness.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.any_eq_true,Bool.or_eq_true,List.mem_range] at cert
    obtain ⟨⟨⟨⟨hn,hs⟩,hu⟩,ha⟩,hb⟩ := cert
    have h : balanced n L := ⟨hn,hu,ha,hb⟩
    exact ⟨L,h,le_antisymm (hl L h) hs⟩
  · rintro s ⟨L,h,rfl⟩
    exact hl L h

end PhysicsLab.EMGeometry.Separation
