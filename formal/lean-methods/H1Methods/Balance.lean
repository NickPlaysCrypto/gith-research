import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Counting independent cuts and clearing a cycle dependence

Finite steps from Alpöge, Ang, Schaeffer and Shallit, *Decidability and Shortest
Strings in Formal Languages*, Theorem 6, Lemma 1 and Corollary 2 (pp. 7–10).

The two components of a cut record refer to the same input position but can
differ. A caller checks legality in the two automata. For vector weights, the
caller supplies a rational nonnegative dependence on a chosen support of cycle
columns and a nonsingular row minor. The estimates here do not select a basic
feasible solution or bound the determinants by a norm inequality.
-/

namespace H1Methods.Balance

/-- Change in the left count minus the right count at one input position. -/
def change (p : Bool × Bool) : ℤ := (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

/-- Read the paired decisions in order with a signed counter. -/
def run (z : ℤ) (l : List (Bool × Bool)) : ℤ := l.foldl (fun n p => n + change p) z

theorem run_append (z : ℤ) (u v : List (Bool × Bool)) :
    run z (u ++ v) = run (run z u) v := by
  simp only [run, List.foldl_append]

theorem run_counts (z : ℤ) (l : List (Bool × Bool)) :
    run z l = z + (l.countP Prod.fst : ℤ) - (l.countP Prod.snd : ℤ) := by
  induction l generalizing z with
  | nil => simp [run]
  | cons p l ih =>
    change run (z + change p) l = _
    rw [ih]
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp [change] <;> ring

theorem balanced_iff (l : List (Bool × Bool)) :
    run 0 l = 0 ↔ l.countP Prod.fst = l.countP Prod.snd := by
  rw [run_counts, zero_add, sub_eq_zero]
  exact Int.ofNat_inj

/-- Equality of counts can hold without any simultaneous cuts. -/
theorem interleaved :
    run 0 [(true, false), (false, true)] = 0 ∧
    ∀ p ∈ [(true, false), (false, true)], p.1 ≠ p.2 := by
  decide

open Matrix

variable {I J : Type*} [Fintype J] [DecidableEq J]

/-- Cramer's rule without division. This identity also holds at a singular
matrix when a solution is given. -/
theorem scaled_solution {M : Matrix J J ℤ} {b : J → ℤ} {x : J → ℚ}
    (hx : ∀ i, (∑ j, (M i j : ℚ) * x j) = (b i : ℚ)) (j : J) :
    ((M.updateCol j b).det : ℚ) = (M.det : ℚ) * x j := by
  let f := Int.castRingHom ℚ
  have h : (M.map f) *ᵥ x = f ∘ b := by
    funext i
    exact hx i
  change f (M.updateCol j b).det = f M.det * x j
  rw [f.map_det, f.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- The absolute determinant counts copies of the retained walk. -/
def copies (A : Matrix I J ℤ) (rows : J → I) : ℕ :=
  (A.submatrix rows id).det.natAbs

/-- Replace a column by the NEGATIVE retained weight, then take its absolute
determinant. Nonnegativity of x ensures the signs agree simultaneously. -/
def multiplicity (A : Matrix I J ℤ) (rows : J → I) (t : I → ℤ) (j : J) : ℕ :=
  ((A.submatrix rows id).updateCol j (fun k => -t (rows k))).det.natAbs

theorem copies_pos {A : Matrix I J ℤ} {rows : J → I}
    (h : (A.submatrix rows id).det ≠ 0) : 0 < copies A rows :=
  Int.natAbs_pos.mpr h

theorem cast_multiplicity {A : Matrix I J ℤ} {t : I → ℤ} {x : J → ℚ}
    (rows : J → I) (hx : ∀ j, 0 ≤ x j)
    (h : ∀ i, (∑ j, (A i j : ℚ) * x j) = -(t i : ℚ)) (j : J) :
    (multiplicity A rows t j : ℚ) = (copies A rows : ℚ) * x j := by
  have he := scaled_solution (M := A.submatrix rows id) (b := fun k => -t (rows k))
    (x := x) (fun k => by rw [Int.cast_neg]; exact h (rows k)) j
  have habs (z : ℤ) : (z.natAbs : ℚ) = |(z : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  unfold multiplicity copies
  rw [habs, habs, he, abs_mul, abs_of_nonneg (hx j)]

/-- The selected rows determine the integer counts. The original dependence
then cancels on every row, including all rows outside the minor. -/
theorem integer_balance {A : Matrix I J ℤ} {t : I → ℤ} {x : J → ℚ}
    (rows : J → I) (hx : ∀ j, 0 ≤ x j)
    (h : ∀ i, (∑ j, (A i j : ℚ) * x j) = -(t i : ℚ)) (i : I) :
    (copies A rows : ℤ) * t i + ∑ j, A i j * (multiplicity A rows t j : ℤ) = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_zero,
    cast_multiplicity rows hx h]
  have he : (∑ j, (A i j : ℚ) * ((copies A rows : ℚ) * x j)) =
      (copies A rows : ℚ) * ∑ j, (A i j : ℚ) * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he, h]
  ring

variable {S E K : Type*}

/-- Signed weight of a word of transitions. -/
def total (w : E → ℤ) (u : List E) : ℤ := (u.map w).sum

theorem total_append (w : E → ℤ) (u v : List E) :
    total w (u ++ v) = total w u + total w v := by
  simp [total]

theorem run_total (z : ℤ) (u : List (Bool × Bool)) : run z u = z + total change u := by
  induction u generalizing z with
  | nil => simp [run, total]
  | cons p u ih =>
    change run (z + change p) u = _
    rw [ih]
    simp [total, add_assoc]

theorem cuts_iff (u : List (Bool × Bool)) :
    total change u = 0 ↔ u.countP Prod.fst = u.countP Prod.snd := by
  simpa only [run_total, zero_add] using balanced_iff u

/-- A visit includes the initial and terminal states. Use an absorbing failure
state to model illegal transitions when the automaton is partial. -/
def Visits (step : S → E → S) (start : S) (u : List E) (v : S) : Prop :=
  ∃ a b, u = a ++ b ∧ a.foldl step start = v

theorem visit_insert {step : S → E → S} {start v : S} {a b c : List E}
    (hc : c.foldl step (a.foldl step start) = a.foldl step start)
    (h : Visits step start (a ++ b) v) :
    Visits step start (a ++ c ++ b) v := by
  obtain ⟨p, q, heq, hp⟩ := h
  rcases List.append_eq_append_iff.mp heq with ⟨u, hu, hb⟩ | ⟨u, ha, _⟩
  · refine ⟨a ++ c ++ u, q, by simp [hb], ?_⟩
    rw [List.foldl_append, List.foldl_append, hc, ← List.foldl_append, ← hu, hp]
  · exact ⟨p, u ++ c ++ b, by simp [ha], hp⟩

/-- Repetitions return to the same state and multiply every signed weight. -/
theorem repeat_closed {step : S → E → S} {start : S} {u : List E}
    (h : u.foldl step start = start) (n : ℕ) :
    let v := (List.replicate n u).flatten
    v.foldl step start = start ∧ v.length = n * u.length ∧
      ∀ w : E → ℤ, total w v = (n : ℤ) * total w u := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨hf, hl, hw⟩ := ih
    dsimp only
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h, List.length_append, hl]
    refine ⟨hf, by rw [Nat.succ_mul, Nat.add_comm], ?_⟩
    intro w
    rw [total_append, hw, Nat.cast_succ]
    ring

/-- Insert one block at each of finitely many chosen visits. Earlier insertions
preserve every old visit, so no ordering assumption on the anchors is needed.
The output word works simultaneously for all additive weights. -/
theorem insert_cycles [DecidableEq K] {step : S → E → S} {start : S}
    {u : List E} {base : K → S} {cycle : K → List E}
    (hv : ∀ i, Visits step start u (base i))
    (hc : ∀ i, (cycle i).foldl step (base i) = base i)
    (s : Finset K) :
    ∃ v : List E, v.foldl step start = u.foldl step start ∧
      (∀ q, Visits step start u q → Visits step start v q) ∧
      v.length = u.length + (∑ i ∈ s, (cycle i).length) ∧
      ∀ w : E → ℤ, total w v = total w u + ∑ i ∈ s, total w (cycle i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u, rfl, fun _ h => h, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨v, hf, hkeep, hl, hw⟩ := ih
    obtain ⟨a, b, hab, ha⟩ := hkeep _ (hv i)
    subst v
    have hloop : (cycle i).foldl step (a.foldl step start) = a.foldl step start := by
      rw [ha, hc]
    refine ⟨a ++ cycle i ++ b, ?_, fun q hq => visit_insert hloop (hkeep q hq), ?_, ?_⟩
    · rw [List.foldl_append, List.foldl_append, hloop, ← List.foldl_append, hf]
    · rw [Finset.sum_insert hi, List.length_append, List.length_append]
      rw [List.length_append] at hl
      rw [add_right_comm, hl, add_assoc, add_comm (∑ j ∈ s, (cycle j).length)]
    · intro w
      rw [Finset.sum_insert hi, total_append, total_append, add_right_comm,
        ← total_append, hw, add_assoc, add_comm (∑ j ∈ s, total w (cycle j))]

/-- Realize positive repetitions of a retained closed walk and arbitrary
nonnegative cycle multiplicities. The formula includes the exact length. -/
theorem realize {step : S → E → S} {start : S} {u : List E}
    {base : J → S} {cycle : J → List E}
    (hu : u.foldl step start = start)
    (hv : ∀ j, Visits step start u (base j))
    (hc : ∀ j, (cycle j).foldl step (base j) = base j)
    {n : ℕ} (hn : 0 < n) (k : J → ℕ) :
    ∃ v : List E, v.foldl step start = start ∧
      (∀ q, Visits step start u q → Visits step start v q) ∧
      v.length = n * u.length + ∑ j, k j * (cycle j).length ∧
      ∀ w : E → ℤ, total w v = (n : ℤ) * total w u + ∑ j, total w (cycle j) * (k j : ℤ) := by
  let t := (List.replicate n u).flatten
  have hvisit : ∀ q, Visits step start u q → Visits step start t q := by
    rintro q ⟨a, b, hab, ha⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨a, b ++ (List.replicate m u).flatten, ?_, ha⟩
    unfold t
    rw [hm, List.replicate_succ, List.flatten_cons, hab, List.append_assoc]
  let d := fun j => (List.replicate (k j) (cycle j)).flatten
  have hd : ∀ j, (d j).foldl step (base j) = base j :=
    fun j => (repeat_closed (hc j) (k j)).1
  obtain ⟨v, hf, hkeep, hl, hw⟩ :=
    insert_cycles (fun j => hvisit _ (hv j)) hd Finset.univ
  obtain ⟨hut, hlt, hwt⟩ := repeat_closed hu n
  refine ⟨v, hf.trans hut, fun q h => hkeep q (hvisit q h), ?_, ?_⟩
  · rw [hl, show t.length = _ from hlt]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (repeat_closed (hc j) (k j)).2.1)
  · intro w
    rw [hw, show total w t = _ from hwt w]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact ((repeat_closed (hc j) (k j)).2.2 w).trans (mul_comm _ _)

/-- A column contains all the count differences on one available cycle. -/
def cycleMatrix (w : I → E → ℤ) (cycle : K → List E) : Matrix I K ℤ :=
  Matrix.of fun i j => total (w i) (cycle j)

/-- Clear a rational cancellation on a chosen independent support, then
insert the cycles at their actual anchors. The exact length exposes both
determinant factors for later bounds. Any nonempty retained walk stays
nonempty, and all of its visited states remain available. -/
theorem balanced_walk {step : S → E → S} {start : S} {u : List E}
    {base : J → S} {cycle : J → List E} {w : I → E → ℤ}
    (hu : u.foldl step start = start)
    (hv : ∀ j, Visits step start u (base j))
    (hc : ∀ j, (cycle j).foldl step (base j) = base j)
    (rows : J → I) (hdet : ((cycleMatrix w cycle).submatrix rows id).det ≠ 0)
    {x : J → ℚ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ i, (∑ j, (total (w i) (cycle j) : ℚ) * x j) = -(total (w i) u : ℚ)) :
    ∃ v : List E, v.foldl step start = start ∧
      (∀ q, Visits step start u q → Visits step start v q) ∧
      u.length ≤ v.length ∧
      v.length = copies (cycleMatrix w cycle) rows * u.length +
        ∑ j, multiplicity (cycleMatrix w cycle) rows (fun i => total (w i) u) j *
          (cycle j).length ∧
      ∀ i, total (w i) v = 0 := by
  let A := cycleMatrix w cycle
  let t := fun i => total (w i) u
  have hn : 0 < copies A rows := copies_pos hdet
  obtain ⟨v, hf, hkeep, hl, hw⟩ := realize hu hv hc hn (multiplicity A rows t)
  refine ⟨v, hf, hkeep, ?_, hl, fun i => (hw (w i)).trans ?_⟩
  · rw [hl]
    exact (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_add_right _ _)
  · exact integer_balance (A := A) (t := t) rows hx h i

/-- One signed difference needs no linear solver. Use as many copies of each
word as the magnitude of the other word's imbalance. The resulting closed
walk accepts equal factor counts even when the cuts interleave. -/
theorem balance_cuts {step : S → (Bool × Bool) → S} {start anchor : S}
    {u c : List (Bool × Bool)} (hu : u.foldl step start = start)
    (hv : Visits step start u anchor) (hc : c.foldl step anchor = anchor)
    (hleft : 0 ≤ total change u) (hright : total change c < 0) :
    ∃ v : List (Bool × Bool), v.foldl step start = start ∧
      (∀ q, Visits step start u q → Visits step start v q) ∧
      v.length = (total change c).natAbs * u.length + (total change u).natAbs * c.length ∧
      v.countP Prod.fst = v.countP Prod.snd := by
  have hn : 0 < (total change c).natAbs := Int.natAbs_pos.mpr hright.ne
  obtain ⟨v, hf, hkeep, hl, hw⟩ :=
    realize (base := fun _ : Unit => anchor) (cycle := fun _ => c)
      hu (fun _ => hv) (fun _ => hc) hn (fun _ => (total change u).natAbs)
  refine ⟨v, hf, hkeep, by simpa using hl, (cuts_iff v).mp ?_⟩
  rw [hw]
  simp only [Fintype.sum_unique, Int.natCast_natAbs, abs_of_neg hright, abs_of_nonneg hleft]
  ring

end H1Methods.Balance
