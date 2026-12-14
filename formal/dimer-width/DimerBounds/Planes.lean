import DimerStrip

/-! At zero activity, every surviving layout is a pair of independent ordinary
planar tilings. The bijection below keeps the two physical layers labelled. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
variable {w n : ℕ}

/-- Each column gives the rows with a rightward edge and the gaps with a vertical edge. -/
abbrev Plane (w n : ℕ) := Fin n → Finset (Fin w) × Finset (Fin (w+1))

def edges (p : Plane w n) : Fin (n+1) → Finset (Fin w) :=
  Fin.cons (α := fun _ => Finset (Fin w)) ∅ (fun j => (p j).1)

def Tiled (p : Plane w n) : Prop :=
  edges p (Fin.last n) = ∅ ∧ ∀ j : Fin n,
    vac (p j).2 0 = 0 ∧ vac (p j).2 w = 0 ∧
    ∀ i : ℕ, i < w →
      vac (edges p j.castSucc) i + vac (edges p j.succ) i +
        vac (p j).2 i + vac (p j).2 (i+1) = 1

def planarCount (w n : ℕ) : ℝ :=
  ∑ p : Plane w n, if Tiled p then 1 else 0

def slice (A : Mask w) (v l : Bool) : Finset (Fin w) :=
  univ.filter fun i => (i, if v then !(colour i.val l) else colour i.val l) ∈ A

def merge (p : Bool → Finset (Fin w)) (v : Bool) : Mask w :=
  univ.filter fun q => q.1 ∈ p (colour q.1.val (if v then !q.2 else q.2))

lemma colour_neg (i : ℕ) (l : Bool) : colour i (!l) = (!(colour i l)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [colour, ih, colour]

lemma colour_twice (i : ℕ) (l : Bool) : colour i (colour i l) = l := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [colour, colour_neg, Bool.not_not, ih]

lemma slice_merge (p : Bool → Finset (Fin w)) (v l : Bool) :
    slice (merge p v) v l = p l := by
  ext i
  cases v <;> simp [slice, merge, colour_twice]

lemma merge_slice (A : Mask w) (v : Bool) :
    merge (slice A v) v = A := by
  ext ⟨i,b⟩
  cases v <;> simp [slice, merge, colour_twice]

def layer (q : Layout w n) (l : Bool) : Plane w n :=
  fun j => (slice (q j).1 false l, slice (q j).2.1 true l)

def stack (p : Bool → Plane w n) : Layout w n :=
  fun j => (merge (fun l => (p l j).1) false, merge (fun l => (p l j).2) true, ∅)

lemma layer_stack (p : Bool → Plane w n) (l : Bool) : layer (stack p) l = p l := by
  funext j
  simp [layer, stack, slice_merge]

def NoVacancies (q : Layout w n) : Prop := ∀ j, (q j).2.2 = ∅

lemma stack_layer (q : Layout w n) (h : NoVacancies q) : stack (layer q) = q := by
  funext j
  simp only [stack, layer, merge_slice, ← h j]

lemma vac_slice (A : Mask w) (v l : Bool) (i : ℕ) :
    vac (slice A v l) i = bit A i (if v then !(colour i l) else colour i l) := by
  by_cases h : i < w <;> simp [vac, bit, h, slice]

lemma layer_edges (q : Layout w n) (l : Bool) (j : Fin (n+1)) :
    edges (layer q l) j = slice (cuts ∅ q j) false l := by
  cases j using Fin.cases with
  | zero => simp [edges, slice, cuts]
  | succ j => simp [edges, layer, cuts]

lemma tiled_iff (q : Layout w n) (h : NoVacancies q) :
    Covered ∅ q ↔ ∀ l, Tiled (layer q l) := by
  have hor (l : Bool) (j : Fin (n+1)) (i : ℕ) :
      vac (edges (layer q l) j) i = bit (cuts ∅ q j) i (colour i l) := by
    rw [layer_edges, vac_slice]; rfl
  have ver (l : Bool) (j : Fin n) (i : ℕ) :
      vac (layer q l j).2 i = vertical (q j).2 i l := by
    exact vac_slice (q j).2.1 true l i
  have empty (j : Fin n) (i : ℕ) : vac (q j).2.2 i = 0 := by
    rw [h j]
    simp [vac]
  simp only [Covered, Tiled, hor, ver, empty, add_zero]
  simp only [layer_edges]
  constructor
  · intro hh l
    refine ⟨by simp [hh.1, slice], fun j => ?_⟩
    exact ⟨(hh.2 j).1 l, (hh.2 j).2.1 l, fun i hi => (hh.2 j).2.2 i hi l⟩
  intro hh
  refine ⟨?_, fun j => ⟨fun l => ((hh l).2 j).1, fun l => ((hh l).2 j).2.1,
    fun i hi l => ((hh l).2 j).2.2 i hi⟩⟩
  rw [← merge_slice (cuts ∅ q (Fin.last n)) false]
  have e : slice (cuts ∅ q (Fin.last n)) false = fun _ => ∅ := funext fun l => (hh l).1
  rw [e]
  simp [merge]

def unstack (q : Layout w n) : Plane w n × Plane w n := (layer q false, layer q true)
def wrap (p : Plane w n × Plane w n) : Layout w n :=
  stack fun l => if l then p.2 else p.1

theorem decouple (w n : ℕ) : partition w 0 n = (planarCount w n)^2 := by
  have hv (q : Layout w n) : vacancies q = 0 ↔ NoVacancies q := by
    simp [vacancies, sum_eq_zero_iff, NoVacancies]
  have toFilter : partition w 0 n =
      ∑ q ∈ univ.filter (NoVacancies (w := w) (n := n)), if Covered ∅ q then (1:ℝ) else 0 := by
    rw [partition, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases h : vacancies q = 0
    · simp [h, (hv q).mp h]
    · simp [zero_pow h, mt (hv q).mpr h]
  have toProd : (planarCount w n)^2 =
      ∑ p : Plane w n × Plane w n, if Tiled p.1 ∧ Tiled p.2 then (1:ℝ) else 0 := by
    rw [planarCount, pow_two, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases hp : Tiled p <;> simp [hp]
  rw [toFilter, toProd]
  refine sum_bij' (fun q _ => unstack q) (fun p _ => wrap p)
    (fun _ _ => mem_univ _) (fun p _ => mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩) ?_ ?_ ?_
  · intro q h
    have eq : (fun l : Bool => if l then (unstack q).2 else (unstack q).1) = layer q := by
      funext l
      cases l <;> rfl
    rw [wrap, eq, stack_layer q (mem_filter.mp h).2]
  · intro p _
    simp [unstack, wrap, layer_stack]
  · intro q h
    simp only [unstack, tiled_iff q (mem_filter.mp h).2, Bool.forall_bool]
    by_cases hs : Tiled (layer q false) ∧ Tiled (layer q true) <;> simp [hs]

end DimerStrip
