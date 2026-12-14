import Mathlib.Data.List.Basic
namespace Ternary
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

/-- Queries are masks. The left child means no hit. -/
inductive Test (α : Type)
  | leaf (a : α)
  | ask (q : ℕ) (no yes : Test α)

def Test.run {α : Type} (x : ℕ) : Test α → α
  | .leaf a => a
  | .ask q no yes => if x &&& q = 0 then no.run x else yes.run x

def Test.height {α : Type} : Test α → ℕ
  | .leaf _ => 0
  | .ask _ l r => max l.height r.height + 1

abbrev Plan := Test (ℕ × Test ℕ)

/-- k consecutive triples with one mark apiece. -/
def normal : ℕ → List ℕ
  | 0 => [0]
  | k+1 => (normal k).flatMap fun x => [8*x+1,8*x+2,8*x+4]

/-- One extra mark. It either doubles a triple or occupies one of the f free bits. -/
def extra : ℕ → ℕ → List ℕ
  | 0,f => (List.range f).map fun j => 2^j
  | k+1,f => ((extra k f).flatMap fun x => [8*x+1,8*x+2,8*x+4]) ++
             ((normal k).flatMap fun x => [8*x+3,8*x+5,8*x+6])

/-- Testing the complement of guess on the local sites. -/
def flagged (x guess : ℕ) : Bool := (x &&& guess) != x

def Valid (c : Plan) (k f : ℕ) : Prop :=
  c.height + 1 ≤ 2*k ∧
  (∀ x ∈ normal k, (c.run x).1 = x) ∧
  (∀ x ∈ extra k f, flagged x (c.run x).1 = true ∧
    (c.run x).2.height ≤ 3 ∧ (c.run x).2.run x = x)

end Ternary
