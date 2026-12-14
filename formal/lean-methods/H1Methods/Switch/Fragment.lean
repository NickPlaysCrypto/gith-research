import H1Methods.Switch.Repair
import H1Methods.Switch.Hardness

/-! Finite obstructions extracted from a failed sofic approximation.
All finite test sets can be enlarged to contain the identity. We define
the test map on the whole group, with conditions only on the fragment. -/
noncomputable section
namespace Switch.Fragment
open Equiv Switch.Repair Switch.Amplify Switch.Presentation Switch.Seed PresentedGroup

variable {G : Type} [Group G]

def Sofic (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G), 1 ∈ F → ∀ η : ℝ, 0 < η →
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (p : G → Perm A),
      p 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, g*h ∈ F → hamming (p g * p h) (p (g*h)) < η) ∧
      (∀ g ∈ F, g ≠ 1 → 1 - move (p g) < η)

variable [DecidableEq G] (F : Finset G)
abbrev Mark := {g : G // g ∈ F ∧ g ≠ 1}

def extend {T : Type} [Group T] (f : Mark F → T) (g : G) :=
  if h : g ∈ F ∧ g ≠ 1 then f ⟨g,h⟩ else 1

theorem extend_one {T : Type} [Group T] (f : Mark F → T) : extend F f 1 = 1 := by
  simp [extend]

theorem ext_word {T : Type} [Group T] (f : Mark F → T) (g : G) :
    FreeGroup.lift f (extend F FreeGroup.of g) = extend F f g := by
  unfold extend
  split <;> simp

def relation (p : G × G) : FreeGroup (Mark F) :=
  let x := extend F FreeGroup.of
  x p.1 * x p.2 * (x (p.1*p.2))⁻¹

def laws : Set (FreeGroup (Mark F)) :=
  relation F '' {p | p.1 ∈ F ∧ p.2 ∈ F ∧ p.1*p.2 ∈ F}

theorem finite_laws : (laws F).Finite :=
  Set.Finite.image _ ((F.finite_toSet.prod F.finite_toSet).subset
    (fun _ h => ⟨h.1,h.2.1⟩))

theorem evaluate (g : G) (hg : g ∈ F) :
    extend F (fun x => x.val) g = g := by
  by_cases h : g = 1
  · rw [h,extend_one]
  · simp [extend,hg,h]

theorem valid_laws : ∀ r ∈ laws F, FreeGroup.lift (fun x : Mark F => x.val) r = 1 := by
  rintro _ ⟨⟨g,h⟩,⟨hg,hh,hgh⟩,rfl⟩
  simp only [relation,map_mul,map_inv,ext_word,evaluate F g hg,evaluate F h hh,
    evaluate F _ hgh,mul_inv_cancel]

theorem good_laws (tf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) : Good (laws F) := by
  intro i hi
  obtain ⟨k,hk,he⟩ := hi.exists_pow_eq_one
  have h := congrArg (toGroup (valid_laws F)) he
  rw [map_pow,map_one,toGroup.of] at h
  exact tf _ i.property.2 (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,h⟩)

theorem obstruction_of_failure (η : ℝ) (hη : 0 < η)
    (fail : ¬ ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (p : G → Perm A),
      p 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, g*h ∈ F → hamming (p g * p h) (p (g*h)) < η) ∧
      (∀ g ∈ F, g ≠ 1 → 1 - move (p g) < η)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Obstruction (laws F) δ := by
  let δ := min η (1/2)
  have hd : δ ≤ η := min_le_left _ _
  refine ⟨δ,lt_min hη (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro A fA nA dA p hp
  by_contra! hn
  apply fail
  refine ⟨A,fA,nA,dA,extend F p,extend_one F p,?_,?_⟩
  · intro g hg h hh hgh
    have e := hp _ ⟨(g,h),⟨hg,hh,hgh⟩,rfl⟩
    simp only [relation,map_mul,map_inv,ext_word] at e
    rw [hamming_move]
    exact lt_of_lt_of_le e hd
  · intro g hg ng
    simp only [extend,dif_pos (show g ∈ F ∧ g ≠ 1 from ⟨hg,ng⟩)]
    exact lt_of_lt_of_le (hn _) hd

/-- The external input is a torsion-free non-sofic group. A finite presentation
of that group is unnecessary. The seed uses just a finite multiplication table. -/
theorem extract (tf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) (ns : ¬Sofic G) :
    ∃ (F : Finset G) (δ : ℝ), (laws F).Finite ∧ Good (laws F) ∧
      0 < δ ∧ δ < 1 ∧ Obstruction (laws F) δ := by
  unfold Sofic at ns
  obtain ⟨F,ns⟩ := not_forall.mp ns
  obtain ⟨_,ns⟩ := Classical.not_imp.mp ns
  obtain ⟨η,ns⟩ := not_forall.mp ns
  obtain ⟨hη,ns⟩ := Classical.not_imp.mp ns
  obtain ⟨δ,hd,hd',obs⟩ := obstruction_of_failure F η hη ns
  exact ⟨F,δ,finite_laws F,good_laws F tf,hd,hd',obs⟩

omit [DecidableEq G] in
theorem marks_finite : Finite (Mark F) :=
  (F.finite_toSet.subset (show {g : G | g ∈ F ∧ g ≠ 1} ⊆ ↑F from fun _ h => h.1)).to_subtype

end Switch.Fragment
