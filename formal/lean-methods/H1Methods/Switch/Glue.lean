import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-! Glue arbitrary copies along two injections into the same group.
An orbit coordinate and an auxiliary factor give explicit conjugating permutations. -/
namespace Switch.Glue
open Equiv

variable {S G : Type*} [Group S] [Group G]

theorem coordinate (u : S →* G) (hu : Function.Injective u) :
    ∃ r : G → S, ∀ s x, r (u s * x) = s * r x := by
  let rel := MulAction.orbitRel u.range G
  let q := Quotient.mk rel
  have hx (x : G) : ∃ k : S, u k * (q x).out = x := by
    have hr : rel x (q x).out := Quotient.exact (q x).out_eq.symm
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    obtain ⟨k,hk⟩ := g.property
    exact ⟨k,by rw [hk]; exact hg⟩
  choose r hr using hx
  refine ⟨r, fun s x => ?_⟩
  have he : q (u s*x) = q x := Quotient.sound (show rel (u s*x) x from
    MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨u s,s,rfl⟩,rfl⟩))
  have e := hr (u s*x)
  rw [he] at e
  apply hu
  apply mul_right_cancel (b := (q x).out)
  rw [map_mul,mul_assoc,hr,e]

def left (G S : Type*) [Group G] : G →* Perm (G × S) where
  toFun g := { toFun := fun p => (g*p.1,p.2)
               invFun := fun p => (g⁻¹*p.1,p.2)
               left_inv := by intro p; simp
               right_inv := by intro p; simp }
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

theorem left_injective : Function.Injective (left G S) := by
  intro x y h
  have := congrArg (fun g : Perm (G × S) => (g (1,1)).1) h
  simpa [left] using this

def straight (u : S →* G) (r : G → S) : Perm (G × S) where
  toFun p := ((u (r p.1*p.2))⁻¹ * p.1,r p.1*p.2)
  invFun p := (u p.2 * p.1,(r (u p.2 * p.1))⁻¹ * p.2)
  left_inv := by intro p; simp only [mul_inv_cancel_left, inv_mul_cancel_left,Prod.mk.eta]
  right_inv := by intro p; simp only [mul_inv_cancel_left, inv_mul_cancel_left,Prod.mk.eta]

def up (G : Type*) (s : S) : Perm (G × S) where
  toFun p := (p.1,s*p.2)
  invFun p := (p.1,s⁻¹*p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem shift_eq (u : S →* G) (r : G → S)
    (hr : ∀ s x, r (u s * x) = s * r x) (s : S) :
    straight u r * left G S (u s) = up G s * straight u r := by
  apply Perm.ext
  rintro ⟨x,m⟩
  change ((u (r (u s*x)*m))⁻¹*(u s*x),r (u s*x)*m) =
    ((u (r x*m))⁻¹*x,s*(r x*m))
  rw [hr,mul_assoc,map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem swap (u v : S →* G) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ (f g : G →* Perm (G × S)), Function.Injective f ∧ Function.Injective g ∧
      ∀ s, f (u s) = g (v s) := by
  obtain ⟨r,hr⟩ := coordinate u hu
  obtain ⟨q,hq⟩ := coordinate v hv
  refine ⟨(MulAut.conj (straight u r)).toMonoidHom.comp (left G S),
    (MulAut.conj (straight v q)).toMonoidHom.comp (left G S),
    (MulAut.conj _).injective.comp left_injective,
    (MulAut.conj _).injective.comp left_injective, fun s => ?_⟩
  change straight u r * left G S (u s) * _ = straight v q * left G S (v s) * _
  rw [shift_eq u r hr,shift_eq v q hq]
  change up G s * straight u r * (straight u r)⁻¹ = up G s * straight v q * (straight v q)⁻¹
  simp

end Switch.Glue
