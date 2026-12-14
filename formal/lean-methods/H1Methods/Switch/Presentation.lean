import Mathlib.GroupTheory.PresentedGroup
import H1Methods.Switch.Local
import H1Methods.Switch.Stabilize

/-! The exact split and joined group presentations including the compensating
free circle. Index none marks a. The spare circle w is free on the split
side and is set equal to z on the joined side. -/
namespace Switch.Presentation
open PresentedGroup

inductive Letter (ι J : Type) where
  | x (i : Option ι)
  | b | c | d | z | w
  | t (i : ι)
  | extra (j : J)

variable {ι J : Type} (R : Set (FreeGroup (Option ι))) (joined : Bool)
open Letter
local notation "L" => Letter ι J
local notation "a" => Letter.x (ι:=ι) (J:=J) none
local notation "F" => (FreeGroup.of : L → FreeGroup L)

def double {G : Type} [Group G] (u v : G) := u * v * u⁻¹ * (v*v)⁻¹

inductive Rel : FreeGroup L → Prop where
  | input (r : FreeGroup (Option ι)) (hr : r ∈ R) : Rel (FreeGroup.lift (F ∘ x) r)
  | ab : Rel (double (F a) (F b))
  | bc : Rel (double (F b) (F c))
  | cd : Rel (double (F c) (F d))
  | da : Rel (double (F d) (F a))
  | link (i : ι) : Rel ((F (t i))⁻¹ * F (x (some i)) * F (t i) * (F a)⁻¹)
  | one : Rel (if joined then (F z)⁻¹ * F a * F z * (F b)⁻¹ else (F z)⁻¹ * F a)
  | two : Rel (if joined then F w * (F z)⁻¹ else F z * (F b)⁻¹)

def rels (J : Type) : Set (FreeGroup (Letter ι J)) := {w | Rel R joined w}
abbrev System (J : Type) := PresentedGroup (rels R joined J)

variable {G : Type} [Group G]

structure Valid (f : L → G) : Prop where
  input : ∀ r ∈ R, FreeGroup.lift (f ∘ x) r = 1
  ab : f a * f b * (f a)⁻¹ = f b * f b
  bc : f b * f c * (f b)⁻¹ = f c * f c
  cd : f c * f d * (f c)⁻¹ = f d * f d
  da : f d * f a * (f d)⁻¹ = f a * f a
  link : ∀ i, (f (t i))⁻¹ * f (x (some i)) * f (t i) = f a
  one : if joined then (f z)⁻¹ * f a * f z = f b else f z = f a
  two : if joined then f w = f z else f z = f b

theorem map_input (φ : FreeGroup L →* G) (r : FreeGroup (Option ι)) :
    φ (FreeGroup.lift (F ∘ x) r) = FreeGroup.lift ((φ ∘ F) ∘ x) r := by
  have e : φ.comp (FreeGroup.lift (F ∘ x)) = FreeGroup.lift ((φ ∘ F) ∘ x) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun e r

theorem valid_canonical : Valid R joined (of : Letter ι J → System R joined J) := by
  let φ := mk (rels R joined J)
  have h (r) (hr : Rel (J:=J) R joined r) : φ r = 1 := one_of_mem (rels:=rels R joined J) hr
  change Valid R joined (φ ∘ F)
  constructor
  · intro r hr
    rw [← map_input]; exact h _ (.input r hr)
  · simpa only [Function.comp_apply,double,map_mul,map_inv,mul_inv_eq_one] using h _ .ab
  · simpa only [Function.comp_apply,double,map_mul,map_inv,mul_inv_eq_one] using h _ .bc
  · simpa only [Function.comp_apply,double,map_mul,map_inv,mul_inv_eq_one] using h _ .cd
  · simpa only [Function.comp_apply,double,map_mul,map_inv,mul_inv_eq_one] using h _ .da
  · intro i; simpa [mul_inv_eq_one] using h _ (.link i)
  · have he := h _ .one
    split <;> rename_i h' <;> simpa [h',mul_inv_eq_one,inv_mul_eq_one] using he
  · have he := h _ .two
    split <;> rename_i h' <;> simpa [h',mul_inv_eq_one] using he

variable {R joined}
theorem satisfies {f : L → G} (v : Valid R joined f) :
    ∀ r ∈ rels R joined J, FreeGroup.lift f r = 1 := by
  intro r hr
  change Rel R joined r at hr
  cases hr with
  | input s hs =>
    rw [map_input]
    have e : FreeGroup.lift f ∘ F = f := by funext i; simp
    rw [e]; exact v.input _ hs
  | ab => simp [double,v.ab]
  | bc => simp [double,v.bc]
  | cd => simp [double,v.cd]
  | da => simp [double,v.da]
  | link i => simp [v.link]
  | one =>
    have h := v.one
    cases joined <;> simp [inv_mul_eq_one, mul_inv_eq_one] at h ⊢ <;> exact h
  | two =>
    have h := v.two
    cases joined <;> simp [mul_inv_eq_one] at h ⊢ <;> exact h

def eval {f : L → G} (v : Valid R joined f) : System R joined J →* G :=
  toGroup (satisfies v)

@[simp] theorem eval_of {f : L → G} (v : Valid R joined f) (i : L) : eval v (of i) = f i :=
  toGroup.of (satisfies v)

end Switch.Presentation
