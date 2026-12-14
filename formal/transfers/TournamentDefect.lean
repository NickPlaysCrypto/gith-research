import Std

/-!
Centered score identity for arbitrary finite lists, allowing repeated vertices.
Each ordered triple is counted separately. The proof uses no Mathlib.
-/
namespace TournamentDefect

variable {α : Type}

def tot (l : List α) (f : α → Int) : Int := (l.map f).sum

private theorem push (l : List α) (f g : α → Int) :
    tot l (fun x => f x + g x) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega

private theorem scale (l : List α) (n : Int) (f : α → Int) :
    tot l (fun x => n * f x) = n * tot l f := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    rw [Int.mul_add, ih]

private theorem swap (l k : List α) (f : α → α → Int) :
    tot l (fun x => tot k (f x)) = tot k (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil =>
    induction k with
    | nil => rfl
    | cons _ _ ih => simp [tot] at *; omega
  | cons x l ih =>
    change tot k (f x) + tot l _ = tot k (fun y => f x y + tot l (fun a => f a y))
    rw [push, ih]

def triples (l : List α) (f : α → α → α → Int) : Int :=
  tot l (fun z => tot l (fun x => tot l (fun y => f x y z)))

private theorem rotate (l : List α) (f : α → α → α → Int) :
    triples l (fun x y z => f y z x) = triples l f := by
  unfold triples
  rw [swap]
  congr 1
  funext a
  exact swap _ _ (fun z y => f y z a)

private theorem lin (l : List α) (f g : α → α → α → Int) :
    triples l (fun x y z => f x y z + g x y z) = triples l f + triples l g := by
  unfold triples
  simp only [push]

private theorem constMul (l : List α) (n : Int) (f : α → α → α → Int) :
    triples l (fun x y z => n * f x y z) = n * triples l f := by
  unfold triples
  simp only [scale]

structure Orientation (α : Type) where
  edge : α → α → Int
  skew : ∀ a b, edge a b = -(edge b a)
  unit : ∀ a b, a ≠ b → edge a b = 1 ∨ edge a b = -1

variable (R : Orientation α)

theorem diag (a : α) : R.edge a a = 0 := by
  have := R.skew a a
  omega

def cyc (a b c : α) : Int :=
  if R.edge a b = R.edge b c ∧ R.edge b c = R.edge c a ∧ R.edge a b ≠ 0 then 1 else 0

def term (a b c : α) := R.edge a c * R.edge b c

def scoreSquare (l : List α) :=
  tot l (fun c => tot l (fun a => R.edge a c) * tot l (fun a => R.edge a c))

private theorem factors (l : List α) : triples l (term R) = scoreSquare R l := by
  unfold triples term scoreSquare
  congr 1
  funext z
  simp only [scale]
  conv =>
    lhs
    arg 2
    ext a
    rw [Int.mul_comm]
  rw [scale]

private theorem localCount [DecidableEq α] (a b c : α) :
    term R a b c + term R b c a + term R c a b + 4 * cyc R a b c =
    (if a = b ∧ b = c then (0:Int) else 1) := by
  unfold term cyc
  by_cases ab : a = b
  · subst b
    by_cases ac : a = c
    · subst c; simp [diag]
    rcases R.unit a c ac with h|h <;> simp [diag, h, ac]
  by_cases bc : b = c
  · subst c
    rcases R.unit b a (Ne.symm ab) with h|h <;> simp [diag, h, ab]
  by_cases ca : c = a
  · subst c
    rcases R.unit a b ab with h|h <;> simp [diag, h, ab, R.skew b a]
  have p := R.skew a c
  have q := R.skew b a
  have t := R.skew c b
  rcases R.unit a b ab with h|h <;> rcases R.unit b c bc with j|j <;>
    rcases R.unit c a ca with k|k <;> simp [ab,p,q,t,h,j,k]

theorem invariant (S : Orientation α) (l : List α) :
    3 * scoreSquare R l + 4 * triples l (cyc R) =
    3 * scoreSquare S l + 4 * triples l (cyc S) := by
  classical
  let f (T : Orientation α) (a b c : α) :=
    term T a b c + term T b c a + term T c a b + 4 * cyc T a b c
  have same : f R = f S := by
    funext a b c
    exact (localCount R a b c).trans (localCount S a b c).symm
  have calcF (T : Orientation α) : triples l (f T) =
      3 * scoreSquare T l + 4 * triples l (cyc T) := by
    unfold f
    rw [lin, lin, lin, constMul]
    have h := rotate l (term T)
    have k := rotate l (fun x y z => term T y z x)
    rw [k,h,factors]
    omega
  rw [← calcF, ← calcF, same]

private theorem zeroCriterion (l : List α) (g : α → Int)
    (pos : ∀ a, 0 ≤ g a) :
    0 ≤ tot l g ∧ (tot l g = 0 ↔ ∀ a ∈ l, g a = 0) := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    have ha := pos a
    change 0 ≤ g a + tot l g ∧ (g a + tot l g = 0 ↔ _)
    rw [List.forall_mem_cons, ← ih.2]
    omega

def noCycles (l : List α) := ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, cyc R a b c = 0

theorem exactTest (S : Orientation α) (l : List α) (hs : noCycles S l) :
    scoreSquare R l = scoreSquare S l ↔ noCycles R l := by
  have check (T : Orientation α) : triples l (cyc T) = 0 ↔ noCycles T l := by
    have pos (a b c : α) : 0 ≤ cyc T a b c := by unfold cyc; split <;> decide
    have p (c a : α) := zeroCriterion l (fun b => cyc T a b c) (pos a · c)
    have q (c : α) := zeroCriterion l (fun a => tot l (fun b => cyc T a b c))
      (fun a => (p c a).1)
    unfold triples
    rw [(zeroCriterion _ _ (fun c => (q c).1)).2]
    constructor
    · intro h a ha b hb c hc
      exact (p c a).2.mp ((q c).2.mp (h c hc) a ha) b hb
    · intro h c hc
      exact (q c).2.mpr (fun a ha => (p c a).2.mpr (fun b hb => h a ha b hb c hc))
  have h := invariant R S l
  have sh := (check S).mpr hs
  rw [← check]
  omega

def isTransitive (l : List α) :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, R.edge a b = 1 → R.edge b c = 1 → R.edge a c = 1

theorem cycleFreeIff (l : List α) : noCycles R l ↔ isTransitive R l := by
  constructor
  · intro h a ha b hb c hc ab bc
    have ne : a ≠ c := by
      intro e
      subst c
      have := R.skew a b
      omega
    rcases R.unit a c ne with h1|h1
    · exact h1
    · have e := h a ha b hb c hc
      have t : R.edge c a = 1 := by rw [R.skew, h1]; decide
      simp [cyc, ab, bc, t] at e
  · intro h a ha b hb c hc
    unfold cyc
    split
    · rename_i w
      have ne : a ≠ b := by
        intro e
        subst b
        exact w.2.2 (diag R a)
      have p := R.skew a b
      have q := R.skew b c
      have t := R.skew c a
      rcases R.unit a b ne with u|u
      · have := h a ha b hb c hc u (by omega)
        omega
      · have := h c hc b hb a ha (by omega) (by omega)
        omega
    · rfl

theorem transitivityTest (S : Orientation α) (l : List α) (hs : isTransitive S l) :
    scoreSquare R l = scoreSquare S l ↔ isTransitive R l :=
  (exactTest R S l ((cycleFreeIff S l).mpr hs)).trans (cycleFreeIff R l)


end TournamentDefect
