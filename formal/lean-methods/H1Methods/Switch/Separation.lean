import H1Methods.Switch.FreeQuotient
import H1Methods.Switch.Model
import H1Methods.Switch.Gap

namespace Switch.Presentation
open Letter PresentedGroup

variable {ι J : Type} {R : Set (FreeGroup (Option ι))}
local notation "L" => Letter ι J
local notation "a" => Letter.x (ι:=ι) (J:=J) none

def assign {T : Type} [Group T] (f : Option ι → T) (B C D Z : T) (t' : ι → T) :
    Letter ι J → T
  | x i => f i
  | b => B
  | c => C
  | d => D
  | z => Z
  | w => Z
  | t i => t' i
  | extra _ => 1

def inputMap (R : Set (FreeGroup (Option ι))) (j : Bool) (J : Type) :
    PresentedGroup R →* System R j J :=
  toGroup (valid_canonical (J:=J) R j).input

@[simp] theorem inputMap_of {j} (i : Option ι) :
    inputMap R j J (of i) = of (x i) := toGroup.of _

theorem input_injective (J : Type) (h : ∀ i, ¬ IsOfFinOrder (of i : PresentedGroup R)) :
    Function.Injective (inputMap R true J) := by
  obtain ⟨H, inst, A,B,C,D,ab,bc,cd,da,hA⟩ := Switch.Model.exists_quad
  have u : ¬ IsOfFinOrder A := fun ha =>
    hA (Higman.trivial_of_finite_order ab bc cd da ha).1
  have v : ¬ IsOfFinOrder B := fun hb =>
    hA (Higman.trivial_of_finite_order bc cd da ab hb).2.2.2
  obtain ⟨f,g,t',Z,if',_,glue,links,joinEq⟩ :=
    Stabilize.join _ _ _ _ (h none) (fun i : ι => h (some i)) u v
  let ρ := assign (J:=J) (f ∘ of) (g B) (g C) (g D) Z t'
  have vρ : Valid R true ρ := by
    constructor
    · have he : FreeGroup.lift (ρ ∘ x) = f.comp (mk R) := by
        apply FreeGroup.ext_hom
        intro i
        rw [FreeGroup.lift_apply_of]; rfl
      intro r hr
      rw [he,MonoidHom.comp_apply,one_of_mem hr,map_one]
    · change f (of none)*g B*(f (of none))⁻¹ = g B*g B
      rw [glue]; simpa only [map_mul,map_inv] using congrArg g ab
    · change g B*g C*(g B)⁻¹ = g C*g C
      simpa only [map_mul,map_inv] using congrArg g bc
    · change g C*g D*(g C)⁻¹ = g D*g D
      simpa only [map_mul,map_inv] using congrArg g cd
    · change g D*f (of none)*(g D)⁻¹ = f (of none)*f (of none)
      rw [glue]; simpa only [map_mul,map_inv] using congrArg g da
    · exact links
    · exact joinEq
    · rfl
  have he : (eval vρ).comp (inputMap R true J) = f := by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,inputMap_of,eval_of]
    rfl
  intro u v huv
  apply if'
  rw [← he,MonoidHom.comp_apply,MonoidHom.comp_apply,huv]

theorem survives (h : ∀ i, ¬ IsOfFinOrder (of i : PresentedGroup R)) :
    (of a : System R true J) ≠ 1 := by
  intro he
  have e := input_injective J h (a₁ := of none) (a₂ := 1)
    (by rw [inputMap_of,map_one]; exact he)
  apply h none
  rw [e]
  exact IsOfFinOrder.one

/-- The exact source-family promise required for separation. -/
def Promise (R : Set (FreeGroup (Option ι))) : Prop :=
  Subsingleton (PresentedGroup R) ∨ ∀ i, ¬IsOfFinOrder (of i : PresentedGroup R)

theorem iso_iff (J : Type) (h : Promise R) :
    Nonempty (System R true J ≃* System R false J) ↔ Subsingleton (PresentedGroup R) := by
  rw [iso_iff_killed]
  exact ⟨fun he => h.resolve_right (fun hi => survives hi he),trivial_kills⟩

theorem pulse_zero (J : Type) (h : Promise R) :
    Gap.distance (System R true J) (System R false J) = 0 ↔ Subsingleton (PresentedGroup R) :=
  (Gap.distance_eq_zero_iff _ _).trans (iso_iff J h)

theorem pulse_one (J : Type) (h : Promise R) :
    Gap.distance (System R true J) (System R false J) = 1 ↔ ¬Subsingleton (PresentedGroup R) :=
  (Gap.distance_eq_one_iff _ _).trans (not_congr (iso_iff J h))

/-- All finite targets have the same representations in both cases.
No condition on the input group is required. -/
def finiteViews (R : Set (FreeGroup (Option ι))) (J T : Type) [Group T] [Finite T] :
    (System R true J →* T) ≃ (System R false J →* T) :=
  finiteHomEquiv.trans finiteHomEquiv.symm

end Switch.Presentation
