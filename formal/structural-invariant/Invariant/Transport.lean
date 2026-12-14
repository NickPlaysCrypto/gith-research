import Mathlib

namespace Invariant

theorem D1_transport {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (h : ∀ a b, R a b → S (f a) (f b)) {a b} (p : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen S (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h _ _ e)

theorem D2_paste {A B C X Y Z : Type*} {f : A → X} {g : B → Y} {k : C → Z}
    {t : A → B} {u : X → Y} {v : B → C} {w : Y → Z}
    (p : ∀ a, g (t a) = u (f a)) (q : ∀ b, k (v b) = w (g b)) (a : A) :
    k (v (t a)) = w (u (f a)) := (q _).trans (congrArg w (p a))

/-- The vertical map labels each column of a sequence of commuting squares. -/
structure Column where
  upper : Type
  lower : Type
  vertical : upper → lower

structure Square (a b : Column) where
  top : a.upper → b.upper
  bottom : a.lower → b.lower
  commutes : ∀ x, b.vertical (top x) = bottom (a.vertical x)

inductive Diagram (a : Column) : Column → Type 1
  | nil : Diagram a a
  | snoc {b c} : Diagram a b → Square b c → Diagram a c

def D2_composite {a b : Column} : Diagram a b → Square a b
  | .nil => ⟨id,id,fun _ => rfl⟩
  | .snoc p q =>
    let s := D2_composite p
    ⟨q.top ∘ s.top,q.bottom ∘ s.bottom,fun x => (q.commutes (s.top x)).trans (congrArg q.bottom (s.commutes x))⟩

/-- Each vertex may have its own fiber, and every edge certifies its action on the observable. -/
inductive Chain {V : Type*} (X : Type*) (obs : X → V) :
    (Y : Type _) → (Y → V) → Type _
  | nil : Chain X obs X obs
  | snoc {Y Z} {o : Y → V} {p : Z → V} :
      Chain X obs Y o → (e : Y ≃ Z) → (∀ y, p (e y) = o y) → Chain X obs Z p

def Chain.equiv {V X obs Y o} (p : @Chain V X obs Y o) : X ≃ Y :=
  match p with
  | .nil => Equiv.refl _
  | .snoc q e _ => q.equiv.trans e

theorem D3_observable {V X obs Y o} (p : @Chain V X obs Y o) (x : X) :
    o (p.equiv x) = obs x := by
  induction p with
  | nil => rfl
  | snoc q e h ih => exact (h _).trans ih

theorem D3_moved {V X obs} (p : @Chain V X obs X obs) (x : X) (h : p.equiv x ≠ x) :
    p.equiv ≠ Equiv.refl X := fun eq => h (congrArg (fun e : X ≃ X => e x) eq)

end Invariant
