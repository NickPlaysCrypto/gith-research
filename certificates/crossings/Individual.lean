import Large
open Finset Cut
namespace GroupCutoff.Strategy
variable {n : ℕ}

def mark (x : Fin n) : Strategy n → Strategy n
  | leaf a => leaf (insert x a)
  | test q l r => test (q.erase x) (mark x l) (mark x r)

theorem mark_spec (x : Fin n) (s : Strategy n) (A : Items n) :
    (mark x s).result A = insert x (s.result (A.erase x)) := by
  induction s with
  | leaf => rfl
  | test q l r hl hr =>
    have eq : Disjoint A (q.erase x) ↔ Disjoint (A.erase x) q := by
      simp only [disjoint_left, mem_erase]
      grind
    simp only [mark,result,eq,hl,hr]
    split <;> rfl

theorem mark_height (x : Fin n) (s : Strategy n) : (mark x s).height = s.height := by
  induction s <;> simp_all [mark,height]

theorem individual (U : Items n) (d : ℕ) : ∃ s, s.height ≤ U.card-1 ∧ OK U d s := by
  induction U using Finset.induction_on generalizing d with
  | empty =>
    exact ⟨leaf ∅, Nat.zero_le _, fun A ha _ => (subset_empty.mp ha).symm⟩
  | @insert x U hx ih =>
    by_cases z : d = 0
    · exact ⟨leaf ∅,Nat.zero_le _,fun A _ ca => (card_eq_zero.mp (ca.trans z)).symm⟩
    by_cases hi : (insert x U).card ≤ d
    · exact ⟨leaf (insert x U),Nat.zero_le _,fun A ha ca =>
        (eq_of_subset_of_card_le ha (by omega)).symm⟩
    obtain ⟨l,hl,gl⟩ := ih d
    obtain ⟨r,hr,gr⟩ := ih (d-1)
    rw [card_insert_of_notMem hx] at hi
    refine ⟨test {x} l (mark x r), ?_, ?_⟩
    · rw [height, mark_height, card_insert_of_notMem hx]
      omega
    intro A ha ca
    rw [result]
    split
    · rename_i h
      have h' := disjoint_singleton_right.mp h
      apply gl _ _ ca
      intro a aa
      exact (mem_insert.mp (ha aa)).resolve_left (by rintro rfl; contradiction)
    · rename_i h
      have ax : x ∈ A := by simpa only [disjoint_singleton_right, not_not] using h
      have sub : A.erase x ⊆ U := by
        intro a mem
        obtain ⟨ne,aa⟩ := mem_erase.mp mem
        exact (mem_insert.mp (ha aa)).resolve_left ne
      rw [mark_spec, gr _ sub (by rw [card_erase_of_mem ax,ca]),insert_erase ax]

def Exact (d n : ℕ) : Prop :=
  RequiresIndividual d n ∧ ∃ s : Strategy n, s.height = n-1 ∧
    ∀ A : Items n, A.card = d → s.result A = A

theorem optimal {d n : ℕ} (lower : RequiresIndividual d n) : Exact d n := by
  obtain ⟨s,hs,ok⟩ := individual (univ : Items n) d
  have good := fun A => ok A (subset_univ _)
  exact ⟨lower,s,le_antisymm (by simpa using hs) (lower _ good),good⟩

theorem large_exact (d n : ℕ) (hd : 591 ≤ d) (hn : d < n) (r : 10*n ≤ 27*d) :
    Exact d n := optimal (large_cutoff d n hd hn r)
#print axioms large_exact
end GroupCutoff.Strategy
