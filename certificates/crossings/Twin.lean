import Product
namespace Ternary

def Normal (xs : List Block) := ∀ a ∈ xs, a.ok
theorem regular {xs : List Block} (h : Normal xs) :
    xs.map Block.guess = xs.map Block.x :=
  List.map_congr_left fun a ha => a.valid.2.1 a.x (h a ha)

theorem regularCost {xs : List Block} (ne : xs ≠ []) :
    firstCost xs + 1 ≤ 2 * triples xs := by
  have := first_bound xs
  have : 0 < xs.length := List.length_pos_iff.mpr ne
  omega

/-- A single OR query. Its support is the union of the local complements
in the disjoint blocks of the left half. -/
def groupProbe (xs : List Block) := xs.any fun a => flagged a.x a.guess

theorem hit {xs : List Block} (h : OneExtra xs) : groupProbe xs = true := by
  induction h with
  | @here b bs bad _ =>
    have e : flagged b.x b.guess = true := (b.valid.2.2 b.x bad).1
    simp [groupProbe,e]
  | @later b bs _ _ ih =>
    unfold groupProbe at *
    simp [ih]

theorem miss {xs : List Block} (h : Normal xs) : groupProbe xs = false := by
  have eq (a : Block) (ha : a ∈ xs) : flagged a.x a.guess = false := by
    have := show a.guess = a.x from a.valid.2.1 a.x (h a ha)
    simp [this,flagged]
  simpa [groupProbe,List.any_eq_false] using eq

def select (xs ys : List Block) : (List ℕ × List ℕ) × ℕ :=
  if groupProbe xs then (((scan xs).1,ys.map Block.guess),(scan xs).2+1)
  else ((xs.map Block.guess,(scan ys).1),(scan ys).2+1)

theorem twoGroups (xs ys : List Block) (x : 2 ≤ xs.length) (y : 2 ≤ ys.length)
    (unique : (OneExtra xs ∧ Normal ys) ∨ (Normal xs ∧ OneExtra ys)) :
    (select xs ys).1 = (xs.map Block.x,ys.map Block.x) ∧
    firstCost xs + firstCost ys + (select xs ys).2 ≤ 2 * (triples xs + triples ys) + 1 := by
  have a := first_bound xs
  have b := first_bound ys
  rcases unique with ⟨hx,hy⟩|⟨hx,hy⟩
  · have d := detected hx
    rw [select,hit hx,if_pos rfl,d.1,regular hy]
    exact ⟨rfl,by dsimp;omega⟩
  · have d := detected hy
    rw [select,miss hx,if_neg (by decide : ¬ false = true),d.1,regular hx]
    exact ⟨rfl,by dsimp;omega⟩

/-- Use 6 triples on the left. The other r-6 can be tiled by at least two
blocks, with all blocks taken from the displayed finite library. -/
inductive Layout : ℕ → ℕ → ℕ → Prop
  | nil : Layout 0 0 0
  | three {k f g} : Layout k f g → Layout (k+3) (f+2) (g+1)
  | four {k f g} : Layout k f g → Layout (k+4) (f+3) (g+1)

theorem layout (r : ℕ) (h : 6 ≤ r) :
    ∃ z g, 4 ≤ z ∧ 2 ≤ g ∧ Layout r z g := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases big : 9 ≤ r
    · obtain ⟨z,g,a,b,t⟩ := ih (r-3) (by omega) (by omega)
      exact ⟨z+2,g+1,by omega,by omega,by simpa [Nat.sub_add_cancel (show 3 ≤ r by omega)] using Layout.three t⟩
    have small : r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases small with rfl|rfl|rfl
    · exact ⟨4,2,by decide,by decide,.three (.three .nil)⟩
    · exact ⟨5,2,by decide,by decide,.three (.four .nil)⟩
    · exact ⟨6,2,by decide,by decide,.four (.four .nil)⟩

end Ternary
