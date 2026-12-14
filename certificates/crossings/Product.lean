import Code3
import Code4
namespace Ternary

/-- An input in disjoint local coordinates. The first-stage queries use c,
and x is available only through the mask tests and the complement probe. -/
structure Block where
  k : ℕ
  f : ℕ
  c : Plan
  x : ℕ
  valid : Valid c k f

def Block.guess (b : Block) := (b.c.run b.x).1
def Block.repair (b : Block) := (b.c.run b.x).2
def Block.ok (b : Block) := b.x ∈ normal b.k
def Block.bad (b : Block) := b.x ∈ extra b.k b.f

inductive OneExtra : List Block → Prop
  | here {b bs} (h : b.bad) (tail : ∀ a ∈ bs, a.ok) : OneExtra (b::bs)
  | later {b bs} (h : b.ok) (tail : OneExtra bs) : OneExtra (b::bs)

def triples : List Block → ℕ
  | [] => 0
  | b::bs => b.k + triples bs

def firstCost : List Block → ℕ
  | [] => 0
  | b::bs => b.c.height + firstCost bs

/-- After all local predictions have been collected, locate the exceptional
block. The count in the second coordinate is additional tests beyond firstCost.
The last block requires no complement probe. -/
def scan : List Block → List ℕ × ℕ
  | [] => ([],0)
  | b::bs =>
    if bs.isEmpty then ([b.repair.run b.x],b.repair.height)
    else if flagged b.x b.guess then
      (b.repair.run b.x :: bs.map Block.guess,b.repair.height+1)
    else
      (b.guess :: (scan bs).1,(scan bs).2+1)

theorem first_bound (bs : List Block) : firstCost bs + bs.length ≤ 2 * triples bs := by
  induction bs with
  | nil => simp [firstCost,triples]
  | cons b bs ih =>
    have := b.valid.1
    simp only [firstCost,triples,List.length_cons]
    omega

theorem detected {bs : List Block} (h : OneExtra bs) :
    (scan bs).1 = bs.map Block.x ∧ (scan bs).2 ≤ bs.length + 2 := by
  induction h with
  | @here b bs h tail =>
    have rest : bs.map Block.guess = bs.map Block.x :=
      List.map_congr_left fun a ha => a.valid.2.1 a.x (tail a ha)
    have hit : flagged b.x b.guess = true := (b.valid.2.2 b.x h).1
    have ht : b.repair.height ≤ 3 := (b.valid.2.2 b.x h).2.1
    have exactB : b.repair.run b.x = b.x := (b.valid.2.2 b.x h).2.2
    rw [scan,hit,if_pos rfl,exactB,rest,List.map_cons,List.length_cons]
    cases bs with
    | nil => simpa using ht
    | cons a as => simp;omega
  | @later b bs h tail ih =>
    have ne : bs ≠ [] := by intro e;subst bs;cases tail
    have correct : b.guess = b.x := b.valid.2.1 b.x h
    have miss : flagged b.x b.guess = false := by simp [correct,flagged]
    rw [scan,miss,if_neg (by decide : ¬ false = true),if_neg (by simpa using ne)]
    simp only [correct,ih.1,List.map_cons,List.length_cons,true_and]
    omega

theorem product {bs : List Block} (h : OneExtra bs) :
    (scan bs).1 = bs.map Block.x ∧ firstCost bs + (scan bs).2 ≤ 2 * triples bs + 2 := by
  obtain ⟨a,b⟩ := detected h
  have := first_bound bs
  exact ⟨a,by omega⟩

/-- Arithmetic tiling by actual certified local codes. Unused free bits
can be padded with zeros. -/
inductive Tiled : ℕ → ℕ → Prop
  | nil : Tiled 0 0
  | cons {k f r z} (c : Plan) (h : Valid c k f) (tail : Tiled r z) : Tiled (k+r) (f+z)

theorem tiling (r : ℕ) (h : 7 ≤ r) : ∃ z, 5 ≤ z ∧ Tiled r z := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases big : 10 ≤ r
    · obtain ⟨z,a,t⟩ := ih (r-3) (by omega) (by omega)
      exact ⟨2+z,by omega,by simpa [show 3+(r-3) = r by omega] using Tiled.cons code3 check3 t⟩
    have small : r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases small with rfl|rfl|rfl
    · exact ⟨5,by decide,.cons code3 check3 (.cons code4 check4 .nil)⟩
    · exact ⟨6,by decide,.cons code4 check4 (.cons code4 check4 .nil)⟩
    · exact ⟨6,by decide,.cons code3 check3 (.cons code3 check3 (.cons code3 check3 .nil))⟩
end Ternary
