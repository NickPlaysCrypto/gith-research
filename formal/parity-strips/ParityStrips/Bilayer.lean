import ParityStrips.Occupancy

/-! Two perfect-matching layers with a shared choice of rungs.
The weight of each rung is counted only once. Zero deletes a rung.
Layer exchange pairs off unequal choices modulo two. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips
variable {w : ℕ}

abbrev Choice (w : ℕ) := Inside w × Mask w

def allowed (A : Mask w) (x : Choice w) (P : Mask w) : Prop :=
  (∀ i, countAt A x.2 x.1 i ≤ 1) ∧ P = gaps A x.2 x.1

def layers (a : Fin w → ℤ) : ℕ → Mask w → Mask w → ℤ
  | 0, A, C => if A = ∅ ∧ C = ∅ then 1 else 0
  | n+1, A, C => ∑ P : Mask w, (∏ i ∈ P, a i) *
      ∑ x : Choice w, ∑ y : Choice w,
        if allowed A x P ∧ allowed C y P then layers a n x.2 y.2 else 0

def bilayer (a : Fin w → ℤ) (n : ℕ) := layers a n ∅ ∅

theorem symmetric_layers (a : Fin w → ℤ) (n : ℕ) (A C : Mask w) :
    layers a n A C = layers a n C A := by
  induction n generalizing A C with
  | zero => simp [layers,and_comm]
  | succ n ih =>
    rw [layers,layers]
    refine sum_congr rfl fun P _ => congrArg (fun t => (∏ i ∈ P, a i)*t) ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [ih x.2 y.2]
    simp only [and_comm]

theorem diagonal_sum {ι : Type} (s : Finset ι) (f : ι → ι → Bit)
    (hs : ∀ i j, f i j = f j i) : ∑ i ∈ s, ∑ j ∈ s, f i j = ∑ i ∈ s, f i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    simp only [sum_insert hi,sum_add_distrib,ih]
    have e : ∑ j ∈ s, f j i = ∑ j ∈ s, f i j := sum_congr rfl fun j _ => hs j i
    rw [e,add_assoc,← add_assoc (∑ j ∈ s, f i j),CharTwo.add_self_eq_zero,zero_add]

theorem diagonal_column (a : Fin w → ℤ) (v : State (Fin w) ℤ) (A : Mask w) :
    column a v A = ∑ P : Mask w, (∏ i ∈ P, a i) *
      ∑ x : Choice w, if allowed A x P then v x.2 else 0 := by
  rw [column_expansion]
  simp only [Choice,Fintype.sum_prod_type, mul_sum]
  rw [sum_comm (f:=fun P E => ∑ B : Mask w,
    (∏ i ∈ P, a i)*(if allowed A (E,B) P then v B else 0))]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun B _ => ?_
  simp only [legal,allowed]
  by_cases h : (∀ i, countAt A B E i ≤ 1) ∧ P = gaps A B E <;>
    simp [h]

theorem diagonal_layers (a : Fin w → ℤ) (n : ℕ) (A : Mask w) :
    (layers a n A A : Bit) = ((strip a n A : ℤ) : Bit) := by
  induction n generalizing A with
  | zero => simp [layers,strip_zero,empty]
  | succ n ih =>
    rw [layers, strip_next, diagonal_column]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_zero]
    refine sum_congr rfl fun P _ => congrArg (fun t => ((∏ i ∈ P, a i) : ℤ) * t : Bit → Bit) ?_
    rw [diagonal_sum]
    · simp [ih]
    intro x y
    rw [symmetric_layers a n x.2 y.2]
    simp only [and_comm]

theorem bilayer_lower (a : Fin w → ℤ) (h : Pattern (partition a) (2^w))
    (r N : ℕ) (c : ℕ → ℝ) (hr : Recurs (fun n => (bilayer a n : ℝ)) r N c) :
    2^w ≤ r := by
  apply obstruction (by positivity) _ hr
  intro n
  rw [bilayer,diagonal_layers]
  exact h n

def rungs (b : Fin w → Bit) (i : Fin w) : ℤ := if b i = 0 then 0 else 1

theorem unit_rungs {b : Fin w → Bit} (hb : ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1)
    (r N : ℕ) (c : ℕ → ℝ) (hr : Recurs (fun n => (bilayer (rungs b) n : ℝ)) r N c) :
    2^w ≤ r := by
  have he : Int.castRingHom Bit ∘ rungs b = b := by
    funext i
    rcases bits (b i) with h|h <;> simp [rungs,h]
  exact bilayer_lower _ (integer_lifts hb _ he).1 _ _ _ hr

end ParityStrips
