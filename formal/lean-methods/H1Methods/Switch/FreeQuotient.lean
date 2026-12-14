import H1Methods.Switch.Presentation
import H1Methods.Switch.Higman
import H1Methods.Switch.FreeTarget

namespace Switch.Presentation
open PresentedGroup Letter

variable {ι J : Type} {R : Set (FreeGroup (Option ι))} {joined : Bool}
local notation "L" => Letter ι J
local notation "a" => Letter.x (ι:=ι) (J:=J) none
local notation "O" => (of : L → System R joined J)

def forget (joined : Bool) : Letter ι J → FreeGroup (Option ι ⊕ J)
  | w => FreeGroup.of (.inl none)
  | z => if joined then FreeGroup.of (.inl none) else 1
  | t i => FreeGroup.of (.inl (some i))
  | extra j => FreeGroup.of (.inr j)
  | _ => 1

def keep : Option ι ⊕ J → Letter ι J
  | .inl none => w
  | .inl (some i) => t i
  | .inr j => extra j

theorem forget_valid : Valid R joined (forget (ι:=ι) (J:=J) joined) := by
  constructor
  · have h : FreeGroup.lift ((forget (ι:=ι) (J:=J) joined) ∘ Letter.x) = 1 := by
      apply FreeGroup.ext_hom; intro i; simp [forget]
    intro r _; simp [h]
  all_goals cases joined <;> simp [forget]

def proj (R : Set (FreeGroup (Option ι))) (joined : Bool) (J : Type) :
    System R joined J →* FreeGroup (Option ι ⊕ J) := eval forget_valid

def inc (R : Set (FreeGroup (Option ι))) (joined : Bool) (J : Type) :
    FreeGroup (Option ι ⊕ J) →* System R joined J := FreeGroup.lift (of ∘ keep)

theorem retract : (proj R joined J).comp (inc R joined J) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro (_|j)
  · rename_i i; cases i <;> simp [inc,proj,forget,keep]
  · simp [inc,proj,forget,keep]

theorem split_kills :
    (of : L → System R false J) a = 1 := by
  let V := valid_canonical (J:=J) R false
  let o := (of : L → System R false J)
  have u : o z = o a := V.one
  have v : o z = o b := V.two
  exact (Switch.split_case _ _ _ _ (o z) V.ab V.bc V.cd V.da
     (inv_mul_eq_one.mpr u) (mul_inv_eq_one.mpr v)).1

theorem trivial_kills (h : Subsingleton (PresentedGroup R)) : O a = 1 := by
  let φ := toGroup (valid_canonical (J:=J) R joined).input
  have he := congrArg φ (h.elim (of none) 1)
  simpa [φ] using he

variable {T : Type} [Group T]

theorem factor (f : System R joined J →* T) (ha : f (O a) = 1) :
    (f.comp (inc R joined J)).comp (proj R joined J) = f := by
  let V := valid_canonical (J:=J) R joined
  have rep (u v : L) (h : O u * O v * (O u)⁻¹ = O v * O v) (hu : f (O u) = 1) :
      f (O v) = 1 := Higman.next_one (by simpa only [map_mul,map_inv] using congrArg f h) hu
  have hb := rep _ _ V.ab ha
  have hc := rep _ _ V.bc hb
  have hd := rep _ _ V.cd hc
  have hx (i : ι) : f (O (x (some i))) = 1 := by
    have he := congrArg f (V.link i)
    simp only [map_mul,map_inv,ha] at he
    exact mul_right_cancel (b:=f (O (t i))) (by
      rw [one_mul]; symm; rw [← inv_mul_eq_one,← mul_assoc]; exact he)
  apply PresentedGroup.ext
  rintro (i|_|_|_|_|_|i|j)
  · cases i <;> simp [proj,inc,forget,ha,hx]
  · simp [proj,forget,hb]
  · simp [proj,forget,hc]
  · simp [proj,forget,hd]
  · have he := V.two
    split at he
    · rename_i h; simp [proj,inc,forget,h,keep,he]
    · rename_i h; simp [proj,inc,forget,h,he,hb]
  all_goals simp [inc,proj,forget,keep]

def freeIso (ha : O a = 1) : System R joined J ≃* FreeGroup (Option ι ⊕ J) :=
  MonoidHom.toMulEquiv (proj R joined J) (inc R joined J)
    (factor (MonoidHom.id _) ha) retract

theorem proj_factor_finite [Finite T] (f : System R joined J →* T) :
    (f.comp (inc R joined J)).comp (proj R joined J) = f := by
  let V := valid_canonical (J:=J) R joined
  exact factor f (Higman.finite_image f V.ab V.bc V.cd V.da).1

def finiteHomEquiv [Finite T] :
    (System R joined J →* T) ≃ (FreeGroup (Option ι ⊕ J) →* T) where
  toFun f := f.comp (inc R joined J)
  invFun g := g.comp (proj R joined J)
  left_inv := proj_factor_finite
  right_inv g := by dsimp only; rw [MonoidHom.comp_assoc,retract,MonoidHom.comp_id]

theorem iso_iff_killed :
    Nonempty (System R joined J ≃* System R false J) ↔ O a = 1 := by
  let e := freeIso (R:=R) (J:=J) split_kills
  constructor
  · rintro ⟨h⟩
    let V := valid_canonical (J:=J) R joined
    by_contra ha
    exact FreeTarget.not_isomorphic _ V.ab V.bc V.cd V.da ha ⟨h.trans e⟩
  · intro ha; exact ⟨(freeIso ha).trans e.symm⟩

end Switch.Presentation
