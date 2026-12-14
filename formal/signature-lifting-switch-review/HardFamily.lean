import Contractible

/-!
The literal E E⁻¹ D D⁻¹ tags are primitive recursive. The finite list of
mitosis laws preserves the original presented group as a subgroup. Thus
the promised family of tagged words inherits the word-problem obstruction,
with arbitrary common free factors. The graph compiler and the topological
interpretation of these groups are separate written arguments.
-/
noncomputable section
namespace Switch.HardFamily
open Switch.Contractible Switch.OneRelation Switch.Presentation Switch.Seed
open Switch.Fragment Switch.Reduction Switch.Repair PresentedGroup Equiv

variable {X : Type}
abbrev Extended (X : Type) := Option (Option X)
def old (x : X) : Extended X := some (some x)
def D : Extended X := none
def E : Extended X := some none

def conjugated (z : Extended X) (x : X) : FreeGroup (Extended X) :=
  (FreeGroup.of z)⁻¹ * FreeGroup.of (old x) * FreeGroup.of z

def diagonal (x : X) : FreeGroup (Extended X) :=
  conjugated D x * (FreeGroup.of (old x) * conjugated E x)⁻¹

def central (t : X × X) : FreeGroup (Extended X) :=
  let a := conjugated E t.1
  let b := FreeGroup.of (old t.2)
  a * b * (b * a)⁻¹

variable (U : Set (FreeGroup X))
def mitosis : Set (FreeGroup (Extended X)) :=
  (FreeGroup.map old '' U) ∪ Set.range diagonal ∪ Set.range central

theorem finiteMitosis [Finite X] (fin : U.Finite) : (mitosis U).Finite :=
  ((fin.image _).union (Set.finite_range _)).union (Set.finite_range _)

def model : Extended X → Perm (PresentedGroup U × PresentedGroup U)
  | none => shear _
  | some none => prodComm _ _
  | some (some x) => firstCopy _ (of x)

theorem modelOnOld :
    (FreeGroup.lift (model U)).comp (FreeGroup.map old) = (firstCopy _).comp (mk U) := by
  apply FreeGroup.ext_hom
  intro x
  rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
  rfl

theorem validModel : ∀ r ∈ mitosis U, FreeGroup.lift (model U) r = 1 := by
  rintro _ ((⟨r, hr, rfl⟩ | ⟨x, rfl⟩) | ⟨⟨x, y⟩, rfl⟩)
  · rw [← MonoidHom.comp_apply, modelOnOld, MonoidHom.comp_apply, one_of_mem hr, map_one]
  · simp only [diagonal, conjugated, map_mul, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one]
    exact shearRelation (of (rels:=U) x)
  · simp only [central, conjugated, map_mul, map_inv, FreeGroup.lift_apply_of,
      mul_inv_eq_one]
    exact (commuteRelation (of (rels:=U) y) (of (rels:=U) x)).eq.symm

theorem oldCompatible :
    FreeGroup.lift ((of (rels:=mitosis U)) ∘ old) = (mk (mitosis U)).comp (FreeGroup.map old) := by
  apply FreeGroup.ext_hom
  intro x
  rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
  rfl

theorem validOld : ∀ r ∈ U, FreeGroup.lift ((of (rels:=mitosis U)) ∘ old) r = 1 := by
  intro r hr
  rw [oldCompatible, MonoidHom.comp_apply]
  exact one_of_mem (Or.inl (Or.inl ⟨r, hr, rfl⟩))

def inclusion : PresentedGroup U →* PresentedGroup (mitosis U) := toGroup (validOld U)

theorem inclusionFaithful : Function.Injective (inclusion U) := by
  have eq : (toGroup (validModel U)).comp (inclusion U) = firstCopy _ := by
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, inclusion, toGroup.of, Function.comp_apply, toGroup.of]
    rfl
  intro x y h
  apply faithful
  rw [← eq, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

theorem inclusionMk : (inclusion U).comp (mk U) = (mk (mitosis U)).comp (FreeGroup.map old) := by
  apply FreeGroup.ext_hom
  intro x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
  exact toGroup.of (validOld U)

def tag : Word (Extended X) := [(E,true), (E,false), (D,true), (D,false)]
def decorate (w : Word X) : Word (Extended X) :=
  tag ++ w.flatMap (fun a => (old a.1, a.2) :: tag)

theorem decoratePrimrec [Primcodable X] : Primrec (decorate (X:=X)) := by
  apply Primrec.list_append.comp (Primrec.const tag)
  apply Primrec.list_flatMap Primrec.id
  exact Primrec.list_cons.comp
    ((Primrec.option_some.comp (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))).pair
      (Primrec.snd.comp Primrec.snd)) (Primrec.const tag)

theorem tagValue : FreeGroup.mk (tag (X:=X)) = 1 := by
  change FreeGroup.of E * (FreeGroup.of E)⁻¹ * FreeGroup.of D * (FreeGroup.of D)⁻¹ =
    (1 : FreeGroup (Extended X))
  group

theorem decorateValue (w : Word X) :
    FreeGroup.mk (decorate w) = FreeGroup.map old (FreeGroup.mk w) := by
  rw [FreeGroup.map.mk, decorate, ← FreeGroup.mul_mk, tagValue, one_mul]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons, List.map_cons, ← FreeGroup.mul_mk, ih]
    have expand (v : Word (Extended X)) : FreeGroup.mk ((old a.1, a.2) :: v) =
        FreeGroup.mk [(old a.1, a.2)] * FreeGroup.mk v := by rw [FreeGroup.mul_mk]; rfl
    rw [expand, tagValue, mul_one, expand (w.map _)]

def query (w : Word (Extended X)) := (FreeGroup.mk w)⁻¹

theorem queryValue (w : Word X) :
    mk (mitosis U) (query (decorate w)) = inclusion U ((mk U (FreeGroup.mk w))⁻¹) := by
  rw [query, decorateValue, map_inv, map_inv, ← MonoidHom.comp_apply, ← inclusionMk]
  rfl

theorem queryTrivial (w : Word X) :
    mk (mitosis U) (query (decorate w)) = 1 ↔ mk U (FreeGroup.mk w) = 1 := by
  rw [queryValue, ← map_one (inclusion U)]
  exact (inclusionFaithful U).eq_iff.trans inv_eq_one

theorem queryOrder (tf : TF U) (w : Word X)
    (ne : mk (mitosis U) (query (decorate w)) ≠ 1) :
    ¬ IsOfFinOrder (mk (mitosis U) (query (decorate w))) := by
  have h := tf _ (mt (queryTrivial U w).mpr ne)
  rw [queryValue]
  intro hf
  obtain ⟨k,hk,he⟩ := hf.exists_pow_eq_one
  rw [← map_pow, ← map_one (inclusion U)] at he
  exact h (isOfFinOrder_inv_iff.mp
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,inclusionFaithful U he⟩))

variable {G : Type} [Group G] [DecidableEq G] {F : Finset G}
variable (J : Word (Extended X) → Type)

/-- Common extra free generators may vary with the literal input code. -/
abbrev family (F : Finset G) (joined : Bool) (v : Word (Extended X)) :=
  Output (add (mitosis U) (query v)) (laws F) joined (J v)

def marker (F : Finset G) (v : Word (Extended X)) : Prop :=
  (of (Letter.x none) : family U J F true v) = 1

theorem markerOnCodes (tf : TF U) (hs : Good (laws F)) (w : Word X) :
    marker U J F (decorate w) ↔ mk U (FreeGroup.mk w) = 1 :=
  (markerIff _ _ (J (decorate w)) hs (queryOrder U tf w)).trans (queryTrivial U w)

theorem isoOnCodes (tf : TF U) (hs : Good (laws F)) (w : Word X) :
    Nonempty (family U J F true (decorate w) ≃* family U J F false (decorate w))
      ↔ mk U (FreeGroup.mk w) = 1 :=
  (isoIff _ _ (J (decorate w)) hs (queryOrder U tf w)).trans (queryTrivial U w)

theorem soficOnCodes (tf : TF U) (hs : Good (laws F)) {δ : ℝ} (hd : 0 < δ)
    (obs : Obstruction (laws F) δ) (w : Word X) :
    Sofic (family U J F true (decorate w)) ↔ mk U (FreeGroup.mk w) = 1 :=
  (soficIff _ _ (J (decorate w)) hs (queryOrder U tf w) hd obs).trans (queryTrivial U w)

/-- The group-theoretic section problem for *any* free cover, including
    one obtained by collapsing a spanning tree in a graph. -/
theorem sectionOfFree {A Y Z : Type} [Group A] (e : A ≃* FreeGroup Y)
    (p : FreeGroup Z →* A) (hp : Function.Surjective p) :
    ∃ s : A →* FreeGroup Z, ∀ a, p (s a) = a := by
  choose f hf using fun y : Y => hp (e.symm (FreeGroup.of y))
  have he : p.comp (FreeGroup.lift f) = e.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro y
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact hf y
  refine ⟨(FreeGroup.lift f).comp e.toMonoidHom, fun a => ?_⟩
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply, he]
  exact e.symm_apply_apply a

theorem sectionOnCodes (tf : TF U) (hs : Good (laws F)) (w : Word X) {Z : Type}
    (p : FreeGroup Z →* family U J F true (decorate w)) (hp : Function.Surjective p) :
    (∃ s : family U J F true (decorate w) →* FreeGroup Z, ∀ a, p (s a) = a)
      ↔ mk U (FreeGroup.mk w) = 1 := by
  constructor
  · rintro ⟨s,hs'⟩
    by_contra h
    exact noHardSection _ _ (J (decorate w)) hs
      (queryOrder U tf w (mt (queryTrivial U w).mp h)) p s hs'
  · intro h
    exact sectionOfFree (freeIso ((markerOnCodes U J tf hs w).mpr h)) p hp

variable [Primcodable X]

/-- The reduction computes the literal tag sequence. Solvers can be partial
    off the image of this sequence. Zero encodes an affirmative answer. -/
theorem noBit (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1))
    (P : Word (Extended X) → Prop)
    (iffP : ∀ w, P (decorate w) ↔ mk U (FreeGroup.mk w) = 1) :
    ¬ Solves (Set.range decorate) (fun v (n : ℕ) => n = 0 ↔ P v) := by
  intro alg
  apply hard
  have ht : ComputablePred (fun n : ℕ => n = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  exact computable_of_promised decoratePrimrec.to_comp (fun w => ⟨w,rfl⟩) ht
    (fun w _ b => Iff.trans b (iffP w)) alg

theorem noSectionDecision (tf : TF U) (hs : Good (laws F))
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1))
    (Z : Word (Extended X) → Type)
    (p : ∀ v, FreeGroup (Z v) →* family U J F true v)
    (hp : ∀ v, Function.Surjective (p v)) :
    ¬ Solves (Set.range decorate) (fun v (n : ℕ) => n = 0 ↔
      ∃ s : family U J F true v →* FreeGroup (Z v), ∀ a, p v (s a) = a) :=
  noBit U hard _ (fun w => sectionOnCodes U J tf hs w _ (hp _))

/-- Conditional undecidability and the sharp approximation threshold for
    H1's group pulse distance on the promised subfamily. -/
theorem hardFamily [Finite X] (fin : U.Finite) (tf : TF U)
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1))
    (tfG : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) (ns : ¬Sofic G) :
    ∃ (F : Finset G) (δ : ℝ), (mitosis U).Finite ∧ Finite (Mark F) ∧
      (laws F).Finite ∧ Good (laws F) ∧ 0 < δ ∧ δ < 1 ∧ Obstruction (laws F) δ ∧
      (¬ Solves (Set.range decorate) (fun v (n : ℕ) => n = 0 ↔ marker U J F v)) ∧
      (¬ Solves (Set.range decorate) (fun v (n : ℕ) => n = 0 ↔
        Nonempty (family U J F true v ≃* family U J F false v))) ∧
      (¬ Solves (Set.range decorate) (fun v (n : ℕ) => n = 0 ↔ Sofic (family U J F true v))) ∧
      (¬ Solves (Set.range decorate) (fun v z =>
        |decode z - Gap.distance (family U J F true v) (family U J F false v)| < 1/2)) ∧
      (∀ ε : ℝ, Solves (Set.range decorate) (fun v z =>
        |decode z - Gap.distance (family U J F true v) (family U J F false v)| ≤ ε)
        ↔ 1/2 ≤ ε) := by
  obtain ⟨F,δ,hfin,hs,hd,hd',obs⟩ := extract tfG ns
  have r : Realizes (fun w : Word X => mk U (FreeGroup.mk w) = 1)
      (Set.range decorate) (family U J F true) (family U J F false) :=
    ⟨decorate, decoratePrimrec.to_comp, fun w => ⟨w,rfl⟩, isoOnCodes U J tf hs⟩
  exact ⟨F, δ, finiteMitosis U fin, marks_finite F, hfin, hs, hd, hd', obs,
    noBit U hard _ (markerOnCodes U J tf hs), noBit U hard _ (isoOnCodes U J tf hs),
    noBit U hard _ (soficOnCodes U J tf hs hd obs), no_approx r hard, closed_error_iff r hard⟩

end Switch.HardFamily
