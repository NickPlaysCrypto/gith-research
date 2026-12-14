import Mathlib

namespace Invariant

/-- The unit coordinate is stored separately. Nonunit coordinates count items of each type. -/
@[ext] structure Counts (ι : Type*) where
  units : ℕ
  other : ι → ℕ

namespace Counts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mass (w : ι → ℕ) (c : Counts ι) := c.units + ∑ i, w i * c.other i
def remaining (c : Counts ι) := ∑ i, c.other i
def canonical (C : ℕ) : Counts ι := ⟨C, fun _ => 0⟩

def addItem (c : Counts ι) (i : ι) : Counts ι :=
  ⟨c.units, fun j => c.other j + if j = i then 1 else 0⟩

def addUnits (c : Counts ι) (a : ℕ) : Counts ι := ⟨c.units + a, c.other⟩

inductive Expand (w : ι → ℕ) : Counts ι → Counts ι → Prop
  | one (c : Counts ι) (i : ι) : Expand w (addItem c i) (addUnits c (w i))

theorem C3_conserves {w : ι → ℕ} {a b : Counts ι} (h : Expand w a b) :
    mass w a = mass w b := by
  cases h with
  | one c i => simp [mass, addItem, addUnits, Nat.mul_add, mul_ite,
      Finset.sum_add_distrib, Nat.add_assoc, Nat.add_comm]

inductive Steps {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (a) : Steps R 0 a a
  | cons {a b c n} : R a b → Steps R n b c → Steps R (n+1) a c

theorem Steps.append {α} {R : α → α → Prop} {a b c : α} {n m}
    (p : Steps R n a b) (q : Steps R m b c) : Steps R (n+m) a c := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa [Nat.succ_add] using Steps.cons h (ih q)

theorem Steps.mapRel {α} {R S : α → α → Prop} (inc : ∀ a b, R a b → S a b)
    {a b n} (p : Steps R n a b) : Steps S n a b := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (inc _ _ h) ih

theorem Steps.reverse {α} {R : α → α → Prop} (sym : ∀ ⦃a b⦄, R a b → R b a)
    {a b n} (p : Steps R n a b) : Steps R n b a := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact ih.append (.cons (sym h) (.nil _))

theorem C3_normalize (w : ι → ℕ) (c : Counts ι) :
    Steps (Expand w) c.remaining c (canonical (mass w c)) := by
  classical
  by_cases hz : ∀ i, c.other i = 0
  · have he : c = canonical (mass w c) := by
      cases c
      simp_all [canonical, mass, funext_iff]
    rw [show c.remaining = 0 by simp [remaining,hz]]
    exact he ▸ Steps.nil _
  · obtain ⟨i,hi⟩ := not_forall.mp hz
    let rest : Counts ι := ⟨c.units, fun j => if j = i then c.other j - 1 else c.other j⟩
    have decomp : addItem rest i = c := by
      apply Counts.ext
      · rfl
      funext j
      by_cases hj : j = i
      · subst j
        simp [addItem,rest]; omega
      · simp [addItem,rest,hj]
    let next := addUnits rest (w i)
    have hstep : Expand w c next := decomp ▸ Expand.one rest i
    have hn : c.remaining = next.remaining + 1 := by
      conv_lhs => rw [← decomp]
      simp [next, addItem, addUnits, remaining, Finset.sum_add_distrib]
    have path :=  C3_normalize w next
    rw [← C3_conserves hstep] at path
    rw [hn]
    exact .cons hstep path
termination_by c.remaining
decreasing_by exact hn ▸ Nat.lt_succ_self _

theorem C3_connect (w : ι → ℕ) (a b : Counts ι) (h : mass w a = mass w b) :
    Steps (fun x y => Expand w x y ∨ Expand w y x) (a.remaining + b.remaining) a b := by
  have left := (C3_normalize w a).mapRel (S := fun x y => Expand w x y ∨ Expand w y x)
    (fun _ _ e => Or.inl e)
  have right := (C3_normalize w b).mapRel (S := fun x y => Expand w x y ∨ Expand w y x)
    (fun _ _ e => Or.inl e)
  rw [h] at left
  exact left.append (right.reverse (fun _ _ e => e.symm))

omit [DecidableEq ι] in
theorem C3_dimension (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : Counts ι) :
    c.units + c.remaining ≤ c.mass w := by
  unfold remaining mass
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => by
    simpa using Nat.mul_le_mul_right (c.other i) (hw i)) _

end Counts

/-- Enumerate the three bounded coordinates. The unit count is forced by the residual. -/
def triples257 : List (ℕ × ℕ × ℕ) :=
  ((List.range 2).flatMap fun d => (List.range 4).flatMap fun c =>
    (List.range 17).map fun b => (b,c,d)).filter fun (b,c,d) => 16*b+81*c+256*d ≤ 257

def counts257 := triples257.map fun (b,c,d) => (257-(16*b+81*c+256*d),b,c,d)

theorem C2_complete (a b c d : ℕ) :
    (a,b,c,d) ∈ counts257 ↔ a+16*b+81*c+256*d = 257 := by
  simp [counts257, triples257, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.ext_iff]
  omega

theorem C2_card : counts257.Nodup ∧ counts257.length = 37 := by decide

theorem C2_short : counts257.filter (fun (a,b,c,d) => a+b+c+d ≤ 12) =
    [(0,11,1,0),(1,0,0,1)] := by decide

end Invariant
