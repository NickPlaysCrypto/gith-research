import H1Methods.Switch.Separation

/-! Adding a disjoint finitely presented test group to the switch.
The seed need only have infinite-order named generators. It need not be
acyclic, perfect or simple. Free generators are accounted for by System. -/
namespace Switch.Seed
open Switch.Presentation PresentedGroup

variable {A B : Type}

def liftWord (i : A → B) : FreeGroup A →* FreeGroup B := FreeGroup.lift (FreeGroup.of ∘ i)

theorem eval_lift {T : Type} [Group T] (i : A → B) (f : B → T) (r : FreeGroup A) :
    FreeGroup.lift f (liftWord i r) = FreeGroup.lift (f ∘ i) r := by
  have he : (FreeGroup.lift f).comp (liftWord i) = FreeGroup.lift (f ∘ i) := by
    apply FreeGroup.ext_hom
    intro l
    simp [liftWord]
  exact DFunLike.congr_fun he r

variable {ι κ : Type}
def left : Option ι → Option (ι ⊕ κ) := Option.map Sum.inl
def right (k : κ) : Option (ι ⊕ κ) := some (.inr k)

variable (R : Set (FreeGroup (Option ι))) (S : Set (FreeGroup κ))
def mix : Set (FreeGroup (Option (ι ⊕ κ))) := (liftWord left '' R) ∪ (liftWord right '' S)
abbrev Combined := PresentedGroup (mix R S)
abbrev Output (j : Bool) (J : Type) := System (mix R S) j J

theorem finite_mix (hR : R.Finite) (hS : S.Finite) : (mix R S).Finite :=
  (hR.image _).union (hS.image _)

theorem lift_ok {U : Set (FreeGroup A)} {V : Set (FreeGroup B)}
    (i : A → B) (sub : liftWord i '' U ⊆ V) :
    ∀ r ∈ U, FreeGroup.lift ((of : B → PresentedGroup V) ∘ i) r = 1 := by
  intro r h
  rw [← eval_lift]
  have he : FreeGroup.lift (of : B → PresentedGroup V) = mk V := by
    apply FreeGroup.ext_hom
    intro l
    rw [FreeGroup.lift_apply_of]; rfl
  rw [he]
  exact one_of_mem (sub ⟨r,h,rfl⟩)

def fromLeft : PresentedGroup R →* Combined R S :=
  toGroup (lift_ok left Set.subset_union_left)
def fromRight : PresentedGroup S →* Combined R S :=
  toGroup (lift_ok right Set.subset_union_right)

@[simp] theorem fromLeft_of (i : Option ι) : fromLeft R S (of i) = of (left i) :=
  toGroup.of _
@[simp] theorem fromRight_of (k : κ) : fromRight R S (of k) = of (right k) :=
  toGroup.of _

def dispatch {T : Type} [Group T] (f : PresentedGroup R →* T) (g : PresentedGroup S →* T) :
    Option (ι ⊕ κ) → T
  | none => f (of none)
  | some (.inl i) => f (of (some i))
  | some (.inr k) => g (of k)

theorem eval_input {U : Set (FreeGroup A)} {T : Type} [Group T]
    (f : PresentedGroup U →* T) (r : FreeGroup A) (h : r ∈ U) :
    FreeGroup.lift (f ∘ of) r = 1 := by
  have he : FreeGroup.lift (f ∘ of) = f.comp (mk U) := by
    apply FreeGroup.ext_hom
    intro l
    rw [FreeGroup.lift_apply_of]; rfl
  rw [he,MonoidHom.comp_apply,one_of_mem h,map_one]

theorem dispatch_ok {T : Type} [Group T] (f : PresentedGroup R →* T) (g : PresentedGroup S →* T) :
    ∀ r ∈ mix R S, FreeGroup.lift (dispatch R S f g) r = 1 := by
  rintro _ (⟨r,h,rfl⟩|⟨r,h,rfl⟩)
  · have hl : dispatch R S f g ∘ left = f ∘ of := by funext i; cases i <;> rfl
    rw [eval_lift,hl]
    exact eval_input f _ h
  · rw [eval_lift]; exact eval_input g _ h

theorem left_injective : Function.Injective (fromLeft R S) := by
  let p := toGroup (dispatch_ok R S (MonoidHom.id _) 1)
  have hp : p.comp (fromLeft R S) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,fromLeft_of]
    unfold p
    rw [toGroup.of]
    cases i <;> rfl
  intro a b h
  change MonoidHom.id _ a = MonoidHom.id _ b
  rw [← hp, MonoidHom.comp_apply,MonoidHom.comp_apply,h]

theorem right_injective : Function.Injective (fromRight R S) := by
  let p := toGroup (dispatch_ok R S 1 (MonoidHom.id _))
  have hp : p.comp (fromRight R S) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro k
    rw [MonoidHom.comp_apply,fromRight_of]
    unfold p
    rw [toGroup.of]; rfl
  intro a b h
  change MonoidHom.id _ a = MonoidHom.id _ b
  rw [← hp,MonoidHom.comp_apply,MonoidHom.comp_apply,h]

def Good {σ : Type} (U : Set (FreeGroup σ)) := ∀ i, ¬IsOfFinOrder (of i : PresentedGroup U)

variable {R S}
theorem good_mix (hR : Good R) (hS : Good S) : Good (mix R S) := by
  have l (i : Option ι) := Stabilize.infinite_map _ (left_injective R S) _ (hR i)
  have r (i : κ) := Stabilize.infinite_map _ (right_injective R S) _ (hS i)
  simp only [fromLeft_of] at l
  simp only [fromRight_of] at r
  rintro (_ | (i|k))
  · exact l none
  · exact l (some i)
  · exact r k

variable (J : Type)
def seedMap (R : Set (FreeGroup (Option ι))) (S : Set (FreeGroup κ)) (j : Bool) :
    PresentedGroup S →* Output R S j J :=
  (inputMap (mix R S) j J).comp (fromRight R S)

theorem seed_injective (hR : Good R) (hS : Good S) :
    Function.Injective (seedMap J R S true) :=
  (input_injective J (good_mix hR hS)).comp (right_injective R S)

theorem mix_kills (h : Subsingleton (PresentedGroup R)) :
    (of (Letter.x none) : Output R S true J) = 1 := by
  have he := congrArg ((inputMap (mix R S) true J).comp (fromLeft R S))
    (h.elim (of none) 1)
  rw [MonoidHom.comp_apply,fromLeft_of,inputMap_of,map_one] at he
  exact he

theorem mixed_iso_iff (h : Promise R) (hs : Good S) :
    Nonempty (Output R S true J ≃* Output R S false J) ↔ Subsingleton (PresentedGroup R) := by
  rw [iso_iff_killed]
  exact ⟨fun e => h.resolve_right (fun hr => survives (good_mix hr hs) e),mix_kills J⟩

theorem mixed_gap (h : Promise R) (hs : Good S) :
    Gap.distance (Output R S true J) (Output R S false J) = 1 ↔
      ¬ Subsingleton (PresentedGroup R) :=
  (Gap.distance_eq_one_iff _ _).trans (not_congr (mixed_iso_iff J h hs))

/-- Every target killing one marked generator sees just the common free group. -/
theorem seed_factor {j : Bool} {T : Type} [Group T] (k : κ)
    (blind : ∀ φ : PresentedGroup S →* T, φ (of k) = 1)
    (f : Output R S j J →* T) :
    (f.comp (inc (mix R S) j J)).comp (proj (mix R S) j J) = f := by
  apply factor
  have e := blind (f.comp (seedMap J R S j))
  simp only [seedMap,MonoidHom.comp_apply,fromRight_of,inputMap_of,right] at e
  have t := congrArg f ((valid_canonical (J:=J) (mix R S) j).link (Sum.inr k))
  rw [map_mul,map_mul,e,mul_one,map_inv,inv_mul_cancel] at t
  exact t.symm

end Switch.Seed
