import Mathlib

namespace Invariant

structure Certificate {X Y : Type*} (P : X → Prop) (Q : Y → Prop) where
  forward : X → Y
  backward : Y → X
  sound : ∀ x, P x → Q (forward x)
  recover : ∀ y, Q y → P (backward y)

namespace Certificate
variable {W X Y Z : Type*} {O : W → Prop} {P : X → Prop} {Q : Y → Prop} {S : Z → Prop}

theorem A1_sat (c : Certificate P Q) : (∃ x, P x) ↔ ∃ y, Q y :=
  ⟨fun ⟨x,h⟩ => ⟨_,c.sound x h⟩, fun ⟨y,h⟩ => ⟨_,c.recover y h⟩⟩

def solutionEquiv (c : Certificate P Q)
    (l : ∀ x, P x → c.backward (c.forward x) = x)
    (r : ∀ y, Q y → c.forward (c.backward y) = y) : Subtype P ≃ Subtype Q where
  toFun x := ⟨_,c.sound _ x.2⟩
  invFun y := ⟨_,c.recover _ y.2⟩
  left_inv x := Subtype.ext (l _ x.2)
  right_inv y := Subtype.ext (r _ y.2)

def identity (P : X → Prop) : Certificate P P := ⟨id,id,fun _ h => h,fun _ h => h⟩

def comp (a : Certificate P Q) (b : Certificate Q S) : Certificate P S :=
  ⟨b.forward ∘ a.forward,a.backward ∘ b.backward,fun _ h => b.sound _ (a.sound _ h),
    fun _ h => a.recover _ (b.recover _ h)⟩

theorem A2_assoc (a : Certificate O P) (b : Certificate P Q) (c : Certificate Q S) :
    (a.comp b).comp c = a.comp (b.comp c) := rfl

theorem A2_identity (a : Certificate P Q) : (identity P).comp a = a ∧ a.comp (identity Q) = a :=
  ⟨rfl,rfl⟩
end Certificate

def Fiber {X V : Type*} (I : X → V) (v : V) := {x // I x = v}

def A3_map {X Y V : Type*} {I : X → V} {J : Y → V}
    (f : X → Y) (h : ∀ x, J (f x) = I x) (v : V) (x : Fiber I v) : Fiber J v :=
  ⟨f x.val,(h _).trans x.property⟩

def A3_equiv {X Y V : Type*} {I : X → V} {J : Y → V}
    (e : X ≃ Y) (h : ∀ x, J (e x) = I x) (v : V) : Fiber I v ≃ Fiber J v where
  toFun := A3_map e h v
  invFun := A3_map e.symm (fun y => by simp [← h]) v
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

end Invariant
