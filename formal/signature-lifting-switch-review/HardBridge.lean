import HardFamily
import Tagged

/-!
Relate the pre-substitution tag list to the literal signed list in Tagged.
The latter is the code for the one varying relation. Instantiate the
prefix probe in the actual switched groups on both branches.
-/
noncomputable section
namespace Switch.HardBridge

open Switch.OneRelation Switch.Presentation Switch.Seed Switch.HardFamily
open Switch.Contractible Switch.Fragment Switch.Reduction Switch.Tagged PresentedGroup

variable {X A : Type}

theorem mkEval (v : Word A) : FreeGroup.mk v = evalWord FreeGroup.of v := by
  rw [← FreeGroup.lift_of_apply (FreeGroup.mk v), FreeGroup.lift_mk]
  unfold evalWord
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨x, _|_⟩ _
  all_goals rfl

theorem rawQuery (w : Word X) : FreeGroup.mk (raw w) = test (query (decorate w)) := by
  rw [mkEval, rawFree, query, decorateValue, mkEval, mapWord]
  have h : FreeGroup.map (old (X:=X)) ∘ FreeGroup.of = FreeGroup.of ∘ src := by
    funext x
    rw [Function.comp_apply, FreeGroup.map.of]
    rfl
  rw [h]

theorem fixedDiagonal (x : X) :
    FreeGroup.mk ((mitosisWord x).flatMap Tagged.pair) = sub (diagonal x) := by
  rw [mkEval, sigmaFree]
  apply congrArg sub
  simp [mitosisWord, evalWord, signed, diagonal, conjugated, D, E, old, dName, eName,
    src, mul_assoc]

theorem fixedCentral (x y : X) :
    FreeGroup.mk ((commuteWord x y).flatMap Tagged.pair) = sub (central (x,y)) := by
  rw [mkEval, sigmaFree]
  apply congrArg sub
  simp [commuteWord, evalWord, signed, central, conjugated, E, old, eName, src, mul_assoc]

theorem pairPrimrec [Primcodable A] : Primrec (Tagged.pair (A:=A)) := by
  have h : Primrec (fun a : A × Bool => some (some a.1)) :=
    Primrec.option_some.comp (Primrec.option_some.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
    (Primrec.list_cons.comp (h.pair (Primrec.const true)) (Primrec.const [(some none,false)]))
    (Primrec.list_cons.comp (Primrec.const (some none,true))
      (Primrec.list_cons.comp (h.pair (Primrec.const false)) (Primrec.const [])))

theorem rawPrimrec [Primcodable X] : Primrec (raw (X:=X)) := by
  have hs : Primrec (fun a : X × Bool => (src a.1,a.2)) :=
    (Primrec.option_some.comp (Primrec.option_some.comp Primrec.fst)).pair Primrec.snd
  have hc : Primrec (chunk (X:=X)) :=
    Primrec.list_append.comp (Primrec.const Tagged.tag) (pairPrimrec.comp hs)
  exact Primrec.list_append.comp
    (Primrec.list_cons.comp (Primrec.const (none,true))
      (Primrec.list_flatMap Primrec.id (hc.comp Primrec.snd))) (Primrec.const Tagged.tag)

variable (U : Set (FreeGroup X))
abbrev Code (X : Type) := Word (Alphabet (Extended X))
def relationSet (v : Code X) := insert (FreeGroup.mk v) (base (mitosis U))

theorem literalCode (w : Word X) :
    relationSet U (raw w) = add (mitosis U) (query (decorate w)) := by
  rw [relationSet, rawQuery, add]

theorem finiteRelationSet [Finite X] (fin : U.Finite) (v : Code X) :
    (relationSet U v).Finite := ((finiteMitosis U fin).image sub).insert _

variable {G : Type} [Group G] [DecidableEq G] {F : Finset G}
variable (J : Code X → Type)
abbrev literal (F : Finset G) (joined : Bool) (v : Code X) :=
  Output (relationSet U v) (laws F) joined (J v)

def letters (F : Finset G) (joined : Bool) (v : Code X) :
    Alphabet (Extended X) → literal U J F joined v :=
  fun i => of (Letter.x (left i))

theorem literalRelation (F : Finset G) (joined : Bool) (v : Code X)
    (r : Code X) (hr : FreeGroup.mk r ∈ relationSet U v) :
    evalWord (letters U J F joined v) r = 1 := by
  let T := literal U J F joined v
  let f : PresentedGroup (relationSet U v) →* T :=
    (inputMap _ joined (J v)).comp (fromLeft _ _)
  have eq : ∀ a, f (of a) = letters U J F joined v a := by
    intro a
    rw [show f = _ from rfl, MonoidHom.comp_apply, fromLeft_of, inputMap_of]
    rfl
  have h := eval_input f _ hr
  rw [mkEval, mapWord] at h
  have el : (FreeGroup.lift (f ∘ of)) ∘ FreeGroup.of = letters U J F joined v := by
    funext x
    rw [Function.comp_apply, FreeGroup.lift_apply_of]
    exact eq x
  rw [← el]
  exact h

/-- No hypothesis about seed goodness, the source word, or a finite image. -/
theorem actualProbe (F : Finset G) (joined : Bool) (w : Word X)
    (a : ℕ → literal U J F joined (raw w))
    (hr : ∀ k, (hk : k < (raw w).length) →
      a (k+1) = a k * signed (letters U J F joined (raw w)) (raw w)[k])
    {j : ℕ} (hj : j ≤ w.length) : probe a j = 1 := by
  apply probeNullFromFixed _ w a hr _ _ hj
  · intro x
    apply literalRelation
    rw [fixedDiagonal]
    exact Or.inr ⟨diagonal x, Or.inl (Or.inr ⟨x,rfl⟩), rfl⟩
  · intro x y
    apply literalRelation
    rw [fixedCentral]
    exact Or.inr ⟨central (x,y), Or.inr ⟨(x,y),rfl⟩, rfl⟩

theorem actualMarker (tf : TF U) (hs : Good (laws F)) (w : Word X) :
    letters U J F true (raw w) none = 1 ↔ mk U (FreeGroup.mk w) = 1 := by
  change (of (Letter.x none) : Output (relationSet U (raw w)) (laws F) true (J (raw w))) = 1 ↔ _
  rw [literalCode]
  exact (markerIff _ _ _ hs (queryOrder U tf w)).trans (queryTrivial U w)

theorem actualIso (tf : TF U) (hs : Good (laws F)) (w : Word X) :
    Nonempty (literal U J F true (raw w) ≃* literal U J F false (raw w))
      ↔ mk U (FreeGroup.mk w) = 1 := by
  unfold literal
  rw [literalCode]
  exact (isoIff _ _ _ hs (queryOrder U tf w)).trans (queryTrivial U w)

variable [Primcodable X]
theorem noLiteralMarkerDecision (tf : TF U) (hs : Good (laws F))
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1)) :
    ¬ Solves (Set.range raw) (fun v (n : ℕ) => n = 0 ↔ letters U J F true v none = 1) := by
  intro alg
  apply hard
  have ht : ComputablePred (fun n : ℕ => n = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  exact computable_of_promised rawPrimrec.to_comp (fun w => ⟨w,rfl⟩) ht
    (fun w _ b => Iff.trans b (actualMarker U J tf hs w)) alg

theorem noLiteralApprox (tf : TF U) (hs : Good (laws F))
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1)) :
    ¬ Solves (Set.range raw) (fun v z =>
      |decode z - Gap.distance (literal U J F true v) (literal U J F false v)| < 1/2) :=
  no_approx ⟨raw,rawPrimrec.to_comp,fun w => ⟨w,rfl⟩,actualIso U J tf hs⟩ hard

/-- The algebraic formulation of a fixed substitution after choosing
    tree paths. Its comparison with every input free generator is trivial
    in the quotient. Every face passes every finite symmetric test. -/
def faceRule {B Z : Type} [Group B] (p : FreeGroup Z →* B)
    (faces : Set (FreeGroup Z)) : Prop :=
  ∃ f : FreeGroup Z →* FreeGroup Z, (∀ z, p (f (FreeGroup.of z)) = p (FreeGroup.of z)) ∧
    ∀ r ∈ faces, ∀ (T : Type) [Fintype T] (ρ : FreeGroup Z →* Equiv.Perm T), ρ (f r) = 1

theorem faceRuleIff {B Z : Type} [Group B] (p : FreeGroup Z →* B)
    (faces : Set (FreeGroup Z)) (hp : Function.Surjective p)
    (hk : p.ker = Subgroup.normalClosure faces) :
    faceRule p faces ↔ ∃ s : B →* FreeGroup Z, ∀ b, p (s b) = b := by
  constructor
  · rintro ⟨f,comp,law⟩
    have eq : p.comp f = p := by apply FreeGroup.ext_hom; exact comp
    have ker : p.ker ≤ f.ker := by
      rw [hk]
      apply Subgroup.normalClosure_le_normal
      intro r hr
      exact MonoidHom.mem_ker.mpr (finiteLaw _ (law r hr))
    choose i hi using (fun b => hp b)
    let s := p.liftOfRightInverse i hi ⟨f,ker⟩
    have fac : s.comp p = f := p.liftOfRightInverse_comp i hi ⟨f,ker⟩
    refine ⟨s, fun b => ?_⟩
    obtain ⟨a,rfl⟩ := hp b
    change p ((s.comp p) a) = p a
    rw [fac, ← MonoidHom.comp_apply, eq]
  · rintro ⟨s,hs⟩
    refine ⟨s.comp p, fun z => hs _, fun r hr T _ ρ => ?_⟩
    have h : p r = 1 := MonoidHom.mem_ker.mp (by rw [hk]; exact Subgroup.subset_normalClosure hr)
    rw [MonoidHom.comp_apply, h, map_one, map_one]

omit [Primcodable X] in
theorem actualFaceRule (tf : TF U) (hs : Good (laws F)) (w : Word X)
    {Z : Type} (p : FreeGroup Z →* literal U J F true (raw w))
    (faces : Set (FreeGroup Z)) (hp : Function.Surjective p)
    (hk : p.ker = Subgroup.normalClosure faces) :
    faceRule p faces ↔ mk U (FreeGroup.mk w) = 1 := by
  rw [faceRuleIff p faces hp hk]
  constructor
  · rintro ⟨s,h⟩
    by_contra hn
    apply noSection (of (Letter.x none) : literal U J F true (raw w)) _ _ p s h
    · exact mt (actualMarker U J tf hs w).mp hn
    · intro T _ ρ
      let V := valid_canonical (J:=J (raw w)) (mix (relationSet U (raw w)) (laws F)) true
      exact (Higman.finite_image ρ V.ab V.bc V.cd V.da).1
  · intro h
    exact sectionOfFree (freeIso ((actualMarker U J tf hs w).mpr h)) p hp

theorem noFaceRuleDecision (tf : TF U) (hs : Good (laws F))
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1))
    (Z : Code X → Type) (p : ∀ v, FreeGroup (Z v) →* literal U J F true v)
    (faces : ∀ v, Set (FreeGroup (Z v)))
    (hp : ∀ v ∈ Set.range raw, Function.Surjective (p v))
    (hk : ∀ v ∈ Set.range raw, (p v).ker = Subgroup.normalClosure (faces v)) :
    ¬ Solves (Set.range raw) (fun v (n : ℕ) => n = 0 ↔ faceRule (p v) (faces v)) := by
  intro alg
  apply hard
  have ht : ComputablePred (fun n : ℕ => n = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  exact computable_of_promised rawPrimrec.to_comp (fun w => ⟨w,rfl⟩) ht
    (fun w _ b => Iff.trans b (actualFaceRule U J tf hs w _ _ (hp _ ⟨w,rfl⟩)
      (hk _ ⟨w,rfl⟩))) alg

/-- Explicit instantiation with the switched groups' defining presentations. -/
def defining (F : Finset G) (v : Code X) :=
  rels (mix (relationSet U v) (laws F)) true (J v)

theorem noDefiningRuleDecision (tf : TF U) (hs : Good (laws F))
    (hard : ¬ ComputablePred (fun w : Word X => mk U (FreeGroup.mk w) = 1)) :
    ¬ Solves (Set.range raw) (fun v (n : ℕ) =>
      n = 0 ↔ faceRule (mk (defining U J F v)) (defining U J F v)) := by
  apply noFaceRuleDecision U J tf hs hard _ (fun v => mk (defining U J F v))
    (defining U J F) (fun v _ => mk_surjective _)
  intro v _
  exact Subgroup.ext (fun _ => MonoidHom.mem_ker.trans mk_eq_one_iff)

end Switch.HardBridge
