import Mathlib

namespace Invariant
inductive Expr where
  | var
  | mul (l r : Expr)

def Expr.leaves : Expr → ℕ
  | .var => 1
  | .mul l r => l.leaves + r.leaves

def Expr.muls : Expr → ℕ
  | .var => 0
  | .mul l r => l.muls + r.muls + 1

def Expr.eval {M : Type*} [Monoid M] (x : M) : Expr → M
  | .var => x
  | .mul l r => l.eval x * r.eval x

def squareTree : ℕ → Expr
  | 0 => .var
  | n+1 => .mul (squareTree n) (squareTree n)

/-- One instruction reads the previous register twice and stores their product. -/
inductive Instruction where | square

def runProgram {M : Type*} [Monoid M] (x : M) (code : List Instruction) : M :=
  code.foldl (fun a _ => a*a) x

def program (n : ℕ) := List.replicate n Instruction.square

theorem G1_counts (n : ℕ) : (squareTree n).leaves = 2^n ∧
    (squareTree n).muls+1 = 2^n ∧ (program n).length = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [squareTree,Expr.leaves,Expr.muls,pow_succ,program,List.length_replicate]
    obtain ⟨hl,hm,_⟩ := ih
    constructor
    · omega
    exact ⟨by omega,trivial⟩

theorem G1_values {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    (squareTree n).eval x = x^(2^n) ∧ runProgram x (program n) = x^(2^n) := by
  induction n generalizing x with
  | zero => simp [squareTree,Expr.eval,runProgram,program]
  | succ n ih =>
    constructor
    · simp [squareTree,Expr.eval,(ih x).1,pow_succ,pow_mul]
    · change runProgram (x*x) (program n) = _
      rw [(ih (x*x)).2, ← pow_two, ← pow_mul, Nat.mul_comm 2, pow_succ]

def Normal {X : Type*} (R : X → X → Prop) (a : X) := ∀ b, ¬ R a b
def Confluent {X : Type*} (R : X → X → Prop) := ∀ {a b c},
  Relation.ReflTransGen R a b → Relation.ReflTransGen R a c →
    ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflTransGen R c d

theorem G2_exists {X : Type*} {R : X → X → Prop} (term : WellFounded (flip R)) (a : X) :
    ∃ n, Relation.ReflTransGen R a n ∧ Normal R n := by
  induction a using term.induction with
  | h a ih =>
    by_cases ha : ∃ b, R a b
    · obtain ⟨b,hb⟩ := ha
      obtain ⟨n,p,hn⟩ := ih b hb
      exact ⟨n,p.head hb,hn⟩
    · exact ⟨a,.refl,fun b h => ha ⟨b,h⟩⟩

private theorem normalStops {X : Type*} {R : X → X → Prop} {n d : X}
    (hn : Normal R n) (p : Relation.ReflTransGen R n d) : n = d := by
  rcases p.cases_head with h|⟨b,h,_⟩
  · exact h
  · exact (hn b h).elim

theorem G2_unique {X : Type*} {R : X → X → Prop} (conf : Confluent R) {a n m : X}
    (p : Relation.ReflTransGen R a n) (q : Relation.ReflTransGen R a m)
    (hn : Normal R n) (hm : Normal R m) : n = m := by
  obtain ⟨d,hd,hd'⟩ := conf p q
  exact (normalStops hn hd).trans (normalStops hm hd').symm

theorem G2_step {X : Type*} {R : X → X → Prop} (conf : Confluent R) {a b n m : X}
    (e : R a b) (p : Relation.ReflTransGen R a n) (q : Relation.ReflTransGen R b m)
    (hn : Normal R n) (hm : Normal R m) : n = m := G2_unique conf p (q.head e) hn hm

def normalMagnitudes (xs : List ℤ) : List ℕ := (xs.map Int.natAbs).mergeSort

theorem G2_magnitudes (xs : List ℤ) :
    (normalMagnitudes xs).Perm (xs.map Int.natAbs) ∧ (normalMagnitudes xs).Pairwise (· ≤ ·) :=
  ⟨List.mergeSort_perm _ _, List.pairwise_mergeSort' (· ≤ ·) _⟩

theorem G2_same_magnitudes (xs ys : List ℤ) :
    normalMagnitudes xs = normalMagnitudes ys ↔ (xs.map Int.natAbs).Perm (ys.map Int.natAbs) := by
  obtain ⟨px,sx⟩ := G2_magnitudes xs
  obtain ⟨py,sy⟩ := G2_magnitudes ys
  constructor
  · intro h
    exact px.symm.trans (h ▸ py)
  · intro h
    exact ((px.trans h).trans py.symm).eq_of_pairwise' sx sy

theorem G3_common {I : Type*} {P : I → Prop} {Q : Prop} (cert : ∀ i, Q → P i) (h : Q) :
    ∀ i, P i := fun i => cert i h

end Invariant
