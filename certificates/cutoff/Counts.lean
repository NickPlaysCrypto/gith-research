import History
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}
abbrev Counts := ℕ → ℕ

def mask (i : Fin n) : List (Items n) → ℕ
  | [] => 0
  | p::ps => 2 * mask i ps + if i ∈ p then 1 else 0

def cells (U : Items n) (ps : List (Items n)) : Counts :=
  fun k => (U.filter fun i => mask i ps = k).card

def mergeCounts (w : Counts) : Counts := fun k => w (2*k) + w (2*k+1)
def avoidCounts (w : Counts) : Counts := fun k => w (2*k)
def takeCounts (w : Counts) : Counts := fun k => w (2*k+1)

theorem avoid_cells (U p : Items n) (ps : List (Items n)) :
    avoidCounts (cells U (p::ps)) = cells (U \ p) ps := by
  funext k
  unfold avoidCounts cells
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_sdiff,mask]
  grind

theorem take_cells (U p : Items n) (ps : List (Items n)) :
    takeCounts (cells U (p::ps)) = cells (U ∩ p) ps := by
  funext k
  unfold takeCounts cells
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_inter,mask]
  grind

theorem merge_cells (U p : Items n) (ps : List (Items n)) :
    mergeCounts (cells U (p::ps)) = cells U ps := by
  funext k
  change avoidCounts (cells U (p::ps)) k + takeCounts (cells U (p::ps)) k = _
  rw [avoid_cells,take_cells]
  have h := card_filter_add_card_filter_not (s := U.filter fun i => mask i ps = k) (fun i => i ∈ p)
  have a : ((U.filter fun i => mask i ps = k).filter fun i => i ∈ p) =
      ((U ∩ p).filter fun i => mask i ps = k) := by ext; simp; tauto
  have b : ((U.filter fun i => mask i ps = k).filter fun i => i ∉ p) =
      ((U \ p).filter fun i => mask i ps = k) := by ext; simp; tauto
  rw [a,b,add_comm] at h
  exact h

/-- Recursive inclusion-exclusion using only the multiplicity of each
membership mask. The most recent positive pool is the low bit. -/
def hypotheses (d : ℕ) : ℕ → Counts → ℕ
  | 0, w => (w 0).choose d
  | r+1, w => hypotheses d r (mergeCounts w) - hypotheses d r (avoidCounts w)

theorem count_exact (U : Items n) (ps : List (Items n)) (d : ℕ) :
    hypotheses d ps.length (cells U ps) = (family U d ps).card := by
  induction ps generalizing U with
  | nil => simp [hypotheses,cells,mask,family]
  | cons p ps ih =>
    rw [List.length_cons,hypotheses,merge_cells,avoid_cells,ih,ih,count_hit]

def residual (w v : Counts) : Counts := fun k => w k - v k
def extend (w v : Counts) : Counts := fun j =>
  if j%2 = 0 then w (j/2) - v (j/2) else v (j/2)

theorem split_cells (U p : Items n) (ps : List (Items n)) :
    let w := cells U ps
    let v := cells (U ∩ p) ps
    (∀ k, v k ≤ w k) ∧ cells (U \ p) ps = residual w v ∧ cells U (p::ps) = extend w v := by
  have sum (k : ℕ) : cells (U \ p) ps k + cells (U ∩ p) ps k = cells U ps k := by
    rw [← avoid_cells,← take_cells]
    exact congrFun (merge_cells U p ps) k
  have a : cells (U \ p) ps = residual (cells U ps) (cells (U ∩ p) ps) := by
    funext k
    exact Nat.eq_sub_of_add_eq (sum k)
  refine ⟨fun k => by have := sum k; omega,a,?_⟩
  funext j
  unfold extend
  split
  · rename_i h
    change cells _ _ _ = residual _ _ (j/2)
    rw [← a, ← avoid_cells, avoidCounts]
    exact congrArg (cells U (p::ps)) (by omega)
  · rename_i h
    rw [← take_cells,takeCounts]
    exact congrArg (cells U (p::ps)) (by omega)

def realisable (d h r : ℕ) (w : Counts) : Prop :=
  ∃ n, ∃ U : Items n, ∃ ps, ps.length = r ∧ cells U ps = w ∧ feasible U d h ps

theorem table_capacity {d h r : ℕ} {w : Counts} (a : realisable d h r w) :
    hypotheses d r w ≤ 2^h := by
  obtain ⟨_,U,ps,rfl,rfl,k⟩ := a
  rw [count_exact]
  exact capacity_history k

theorem table_split {d h r : ℕ} {w : Counts} (a : realisable d (h+1) r w) :
    ∃ v : Counts, (∀ k, v k ≤ w k) ∧ realisable d h r (residual w v) ∧
      realisable d h (r+1) (extend w v) := by
  obtain ⟨n,U,ps,rfl,rfl,f⟩ := a
  obtain ⟨p,l,r⟩ := branch_history f
  obtain ⟨b,c,e⟩ := split_cells U p ps
  exact ⟨cells (U ∩ p) ps,b,⟨n,U \ p,ps,rfl,c,l⟩,n,U,p::ps,rfl,e,r⟩

#print axioms count_exact
#print axioms table_split
end GroupCutoff.Strategy
