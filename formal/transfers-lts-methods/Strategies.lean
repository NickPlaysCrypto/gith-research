import Std

/-! Standalone transfer lemmas. See README.md for source cases and limits.
The core results use abstract state types and no Mathlib dependencies. -/
namespace MethodLibrary

namespace Visits

variable {α : Type} [DecidableEq α]

def visits (x : α) : List α → Nat
  | [] => 0
  | a :: xs => (if x = a then 1 else 0) + visits x xs

/-- A finite universe is allowed to contain duplicates. They weaken the bound.
The path may be adaptive. No probability distribution is assumed. -/
theorem budget (path domain : List α) (cost : α → Nat) (cap : Nat)
    (covered : ∀ x ∈ path, x ∈ domain)
    (bounded : ∀ x ∈ domain, visits x path ≤ cap) :
    (path.map cost).sum ≤ cap * (domain.map cost).sum := by
  have single (a : α) (ha : a ∈ domain) :
      cost a ≤ (domain.map (fun x => (if x = a then 1 else 0) * cost x)).sum := by
    clear covered bounded
    induction domain with
    | nil => simp at ha
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | h
      · simp
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  have sum_add (f g : α → Nat) (l : List α) :
      (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    induction l with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have charge (xs : List α) (cov : ∀ x ∈ xs, x ∈ domain) :
      (xs.map cost).sum ≤ (domain.map (fun x => visits x xs * cost x)).sum := by
    induction xs with
    | nil => simp [visits]
    | cons a xs ih =>
      rw [List.map_cons, List.sum_cons]
      have h := Nat.add_le_add (single a (cov a (by simp)))
        (ih fun x hx => cov x (List.mem_cons_of_mem a hx))
      simp only [visits, Nat.add_mul]
      rw [sum_add (fun x => (if x = a then 1 else 0) * cost x)
                  (fun x => visits x xs * cost x)]
      exact h
  apply Nat.le_trans (charge path covered)
  clear single charge covered
  induction domain with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (bounded a (by simp)))
      (ih fun x hx => bounded x (List.mem_cons_of_mem a hx))

/-- At threshold t the k-th ambient moment pays for every exceptional visit
with a factor of cap. For a useful count take t positive. -/
theorem moment (path domain : List α) (cost : α → Nat) (cap t k : Nat)
    (covered : ∀ x ∈ path, x ∈ domain)
    (bounded : ∀ x ∈ domain, visits x path ≤ cap) :
    (path.filter fun x => decide (t ≤ cost x)).length * t ^ k ≤
      cap * (domain.map (fun x => cost x ^ k)).sum := by
  apply Nat.le_trans _ (budget path domain (fun x => cost x ^ k) cap covered bounded)
  clear covered bounded
  induction path with
  | nil => simp
  | cons a xs ih =>
    by_cases h : t ≤ cost a
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons,
        Nat.succ_mul, List.map_cons, List.sum_cons]
      rw [Nat.add_comm]
      exact Nat.add_le_add (Nat.pow_le_pow_left h _) ih
    · simp [h]
      omega

/-- Direct bound on the exceptional *cost*, using one extra moment. -/
theorem tail (path domain : List α) (cost : α → Nat) (cap t k : Nat)
    (covered : ∀ x ∈ path, x ∈ domain)
    (bounded : ∀ x ∈ domain, visits x path ≤ cap) :
    ((path.filter fun x => decide (t ≤ cost x)).map cost).sum * t ^ k ≤
      cap * (domain.map (fun x => cost x ^ (k+1))).sum := by
  apply Nat.le_trans _ (budget path domain (fun x => cost x ^ (k+1)) cap covered bounded)
  clear covered bounded
  induction path with
  | nil => simp
  | cons a xs ih =>
    by_cases h : t ≤ cost a
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons,
        List.sum_cons, Nat.add_mul]
      apply Nat.add_le_add _ ih
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    · simp [h]
      omega

end Visits

namespace Return

variable {α β : Type}

/-- A return need not stay in its normal form at intermediate times.
Prove the intermediate postcondition and the next checkpoint simultaneously. -/
theorem pair (path : Nat → α) (param : Nat → β)
    (checkpoint between : β → α → Prop)
    (init : checkpoint (param 0) (path 0))
    (step : ∀ k, checkpoint (param k) (path (2*k)) →
       between (param k) (path (2*k+1)) ∧
       checkpoint (param (k+1)) (path (2*k+2))) (n : Nat) :
    checkpoint (param n) (path (2*n)) ∧ between (param n) (path (2*n+1)) := by
  have h (k : Nat) : checkpoint (param k) (path (2*k)) := by
    induction k with
    | zero => exact init
    | succ k ih => rw [Nat.mul_succ]; exact (step k ih).2
  exact ⟨h n, (step n (h n)).1⟩

/-- A nonnegative integer potential that loses at least one unit per live
step forces a hit by the initial budget. No absorbing-state assumption. -/
theorem hit (path : Nat → α) (energy : α → Nat) (goal : α → Prop)
    (drop : ∀ n, ¬goal (path n) → energy (path (n+1)) < energy (path n)) :
    ∃ n ≤ energy (path 0), goal (path n) := by
  apply Classical.byContradiction
  intro never
  have avoid (i : Nat) (hi : i ≤ energy (path 0)) : ¬goal (path i) :=
    fun h => never ⟨i, hi, h⟩
  have h (i : Nat) (hi : i ≤ energy (path 0) + 1) :
      energy (path i) + i ≤ energy (path 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := drop i (avoid i (by omega))
      have := ih (by omega)
      omega
  have := h (energy (path 0) + 1) (Nat.le_refl _)
  omega

end Return

namespace Symmetry

variable {α : Type}

/-- The chosen normalization can depend on the input. Only the transport
direction from a putative solution to a representative is required. -/
theorem exclude (P : α → Prop) (reps : List α) (normalize : α → α)
    (covers : ∀ x, normalize x ∈ reps)
    (transport : ∀ x, P x → P (normalize x))
    (ruledOut : ∀ y ∈ reps, ¬ P y) : ∀ x, ¬ P x :=
  fun x hx => ruledOut _ (covers x) (transport x hx)

/-- A decidable necessary test is enough to rule out every solution.
A surviving representative need not itself be a solution. -/
theorem filter (P : α → Prop) (reps : List α) (normalize : α → α)
    (test : α → Bool) (covers : ∀ x, normalize x ∈ reps)
    (transport : ∀ x, P x → P (normalize x))
    (necessary : ∀ x, P x → test x = true)
    (checked : reps.any test = false) : ∀ x, ¬ P x := by
  apply exclude P reps normalize covers transport
  intro y hy hp
  have : reps.any test = true := List.any_eq_true.mpr ⟨y, hy, necessary y hp⟩
  simp [checked] at this

end Symmetry

namespace Circuit

/-- Variables, conjunction and XOR suffice for the search below. -/
inductive Gate (ι : Type) where
  | input (i : ι)
  | both (a b : Gate ι)
  | diff (a b : Gate ι)

variable {ι : Type}

def scalar (x : ι → Bool) : Gate ι → Bool
  | .input i => x i
  | .both a b => scalar x a && scalar x b
  | .diff a b => xor (scalar x a) (scalar x b)

def packed (w : ι → Nat) : Gate ι → Nat
  | .input i => w i
  | .both a b => packed w a &&& packed w b
  | .diff a b => packed w a ^^^ packed w b

theorem project (g : Gate ι) (w : ι → Nat) (j : Nat) :
    (packed w g).testBit j = scalar (fun i => (w i).testBit j) g := by
  induction g with
  | input => rfl
  | both a b ha hb => simp [scalar, packed, Nat.testBit_and, ha, hb]
  | diff a b ha hb => simp [scalar, packed, Nat.testBit_xor, ha, hb]

/-- A zero word rules out every assignment represented by one of its lanes.
Completeness of the lanes is a separate obligation of the application. -/
theorem reject (g : Gate ι) (w : ι → Nat) (x : ι → Bool)
    (covered : ∃ j, ∀ i, (w i).testBit j = x i)
    (checked : packed w g = 0) : scalar x g = false := by
  obtain ⟨j, hj⟩ := covered
  rw [← funext hj, ← project, checked]
  simp

end Circuit

namespace Decimal

/-- A309417-inspired finite transfer. Center the decimal sum at nine. -/
def dev (x : Nat) : Nat :=
  let s := x / 10 + x % 10
  (9 - s) + (s - 9)

theorem fourth : ((List.range 100).map (fun x => dev x ^ 4)).sum = 65010 := by
  decide +kernel

/-- Uniform over all orderings and adaptive choices in the decimal box. -/
theorem outliers (path : List Nat) (range : ∀ x ∈ path, x < 100)
    (cap : Nat) (limited : ∀ x < 100, Visits.visits x path ≤ cap) :
    (path.filter fun x => decide (8 ≤ dev x)).length ≤ (cap * 65010) / 4096 := by
  have h := Visits.moment path (List.range 100) dev cap 8 4
    (fun x hx => List.mem_range.mpr (range x hx))
    (fun x hx => limited x (List.mem_range.mp hx))
  rw [fourth] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr h

/-- The cost majorant is false without the visit condition. -/
theorem repeatedCost : ([0,0].map dev).sum > ([0].map dev).sum := by decide
end Decimal

namespace Pell

/-- The hidden residual of A228934 uses t = q - b√11, starting at
199 - 60√11. We check its algebraic return law, independently of rounding. -/
abbrev Point := Int × Int
def normOne (z : Point) := z.1 ^ 2 - 11 * z.2 ^ 2 = 1
def square (z : Point) : Point :=
  (z.1 ^ 2 + 11 * z.2 ^ 2, 2 * z.1 * z.2)

theorem preserve (z : Point) (h : normOne z) :
    normOne (square z) ∧ (square z).1 = 2*z.1^2 - 1 := by
  unfold normOne at *
  simp only [square]
  constructor
  · have hh := congrArg (fun x : Int => x^2) h
    grind
  · omega

def phase : Nat → Point
  | 0 => (199,60)
  | k+1 => square (phase k)

/-- At an intermediate checkpoint emit the second digit and retain b.
Recover q exactly from this digit before squaring. -/
def next (z : Point) : Point := (4 * (z.1 + 1), z.2)
def resume (z : Point) : Point := square (z.1 / 4 - 1, z.2)
def path : Nat → Point
  | 0 => (199,60)
  | k+1 => if k % 2 = 0 then next (path k) else resume (path k)

theorem law (n : Nat) :
    (path (2*n) = phase n ∧ normOne (phase n)) ∧
    path (2*n+1) = next (phase n) := by
  apply Return.pair path phase (fun p z => z = p ∧ normOne p) (fun p z => z = next p)
  · constructor
    · rfl
    · unfold phase normOne
      decide
  · intro k hk
    obtain ⟨he, hn⟩ := hk
    have hmid : path (2*k+1) = next (phase k) := by
      rw [path, if_pos (by omega), he]
    refine ⟨hmid, ?_, (preserve _ hn).1⟩
    rw [path, if_neg (by omega), hmid, phase]
    simp only [resume, next]
    have : 4 * ((phase k).1 + 1) / 4 - 1 = (phase k).1 := by omega
    rw [this]

theorem digits (n : Nat) :
    (path (2*n+1)).1 = 4 * ((path (2*n)).1 + 1) ∧
    (path (2*n+2)).1 = 2 * (path (2*n)).1 ^ 2 - 1 := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := law n
  have hd := (law (n+1)).1.1
  rw [Nat.mul_succ] at hd
  rw [ha,hc,hd,phase]
  exact ⟨rfl, (preserve _ hb).2⟩

end Pell

namespace OddCycle
open Circuit

/-- Five positions on a closed walk. Adjacent colors must differ. -/
abbrev X := Bool × Bool × Bool × Bool × Bool
def proper (x : X) : Prop :=
  x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.1 ∧
  x.2.2.2.1 ≠ x.2.2.2.2 ∧ x.2.2.2.2 ≠ x.1

def canon (x : X) : X :=
  (false, xor x.1 x.2.1, xor x.1 x.2.2.1, xor x.1 x.2.2.2.1, xor x.1 x.2.2.2.2)

theorem transport (x : X) (h : proper x) : proper (canon x) := by
  rcases x with ⟨a,b,c,d,e⟩
  cases a <;> simp [proper, canon] at h ⊢ <;> exact h

def assignment (x : X) (i : Fin 5) : Bool :=
  [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2].getD i.val false
def word (i : Fin 5) : Nat :=
  [0,0xAAAA,0xCCCC,0xF0F0,0xFF00].getD i.val 0
def lane (j : Fin 16) : X :=
  (false, j.val.testBit 0, j.val.testBit 1, j.val.testBit 2, j.val.testBit 3)
def reps := (List.finRange 16).map lane

theorem covers (x : X) : canon x ∈ reps := by
  rcases x with ⟨a,b,c,d,e⟩
  exact (show ∀ a b c d e : Bool, canon (a,b,c,d,e) ∈ reps by decide +kernel) a b c d e

theorem covered (x : X) (hx : x ∈ reps) :
    ∃ j : Nat, ∀ i, (word i).testBit j = assignment x i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨j.val, (show ∀ k : Fin 16, ∀ i : Fin 5,
    (word i).testBit k.val = assignment (lane k) i by decide +kernel) j⟩

def edge (a b : Fin 5) : Gate (Fin 5) := .diff (.input a) (.input b)
def check : Gate (Fin 5) :=
  .both (.both (edge 0 1) (edge 1 2)) (.both (edge 2 3) (.both (edge 3 4) (edge 4 0)))

theorem necessary (x : X) (h : proper x) : scalar (assignment x) check = true := by
  have neq (a b : Bool) (ab : a ≠ b) : xor a b = true := by
    cases a <;> cases b <;> simp_all
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  change ((xor x.1 x.2.1 && xor x.2.1 x.2.2.1) &&
    (xor x.2.2.1 x.2.2.2.1 && (xor x.2.2.2.1 x.2.2.2.2 && xor x.2.2.2.2 x.1))) = true
  rw [neq _ _ h1, neq _ _ h2, neq _ _ h3, neq _ _ h4, neq _ _ h5]
  rfl

/-- A single 16-lane certificate suffices for all 32 colorings. -/
theorem impossible : ∀ x, ¬ proper x := by
  apply Symmetry.exclude proper reps canon covers transport
  intro x hx hp
  have no := Circuit.reject check word _ (covered x hx) (by decide +kernel)
  rw [necessary x hp] at no
  contradiction

/-- Export the obstruction to an arbitrary ambient graph. Even repeated
vertices on the walk are permitted. -/
theorem obstruction {V : Type} (E : V → V → Prop) (a b c d e : V)
    (ab : E a b) (bc : E b c) (cd : E c d) (de : E d e) (ea : E e a) :
    ¬ ∃ color : V → Bool, ∀ x y, E x y → color x ≠ color y := by
  rintro ⟨color,h⟩
  exact impossible (color a,color b,color c,color d,color e)
    ⟨h _ _ ab, h _ _ bc, h _ _ cd, h _ _ de, h _ _ ea⟩

end OddCycle

end MethodLibrary
