import Bridge
open Finset
namespace GroupCutoff.Strategy.Sparse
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

/-- With as many marks as disjoint positive triples, two questions
per triple suffice. The argument does not assume the marks beforehand. -/
theorem full {U : Items n} {ps : List (Items n)}
    (sep : ps.Pairwise Disjoint) (size : ∀ p ∈ ps, p.card = 3) :
    feasible U ps.length (2*ps.length) ps := by
  induction ps with
  | nil =>
    refine ⟨leaf ∅,le_rfl,?_⟩
    intro A m
    exact (card_eq_zero.mp ((family_iff ..).mp m).2.1).symm
  | cons p ps ih =>
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨s,ht,ok⟩ := ih tail (fun q m => size q (List.mem_cons_of_mem _ m))
    have step (A : Items n) (m : A ∈ family U (p::ps).length (p::ps))
        (x : Fin n) (xp : x ∈ p) (xa : x ∈ A) : (mark x s).result A = A := by
      obtain ⟨sub,sz,hit⟩ := (family_iff ..).mp m
      have subm : A.erase x ∈ family U ps.length ps := by
        refine (family_iff ..).mpr ⟨(erase_subset ..).trans sub,?_,?_⟩
        · rw [card_erase_of_mem xa,sz,List.length_cons,Nat.add_sub_cancel]
        · intro q mq
          obtain ⟨a,ha,aq⟩ := not_disjoint_iff.mp (hit q (List.mem_cons_of_mem _ mq))
          have ne : a ≠ x := by
            rintro rfl
            exact disjoint_left.mp (off q mq) xp aq
          exact not_disjoint_iff.mpr ⟨a,mem_erase.mpr ⟨ne,ha⟩,aq⟩
      rw [mark_spec,ok _ subm,insert_erase xa]
    obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp (size p (List.mem_cons_self ..))
    refine ⟨test {x} (test {y} (mark z s) (mark y s)) (mark x s),?_,?_⟩
    · simp only [height,mark_height,List.length_cons];omega
    intro A m
    have hit := ((family_iff ..).mp m).2.2 p (List.mem_cons_self ..)
    rw [eq,disjoint_insert_right,disjoint_insert_right,disjoint_singleton_right] at hit
    simp only [result,disjoint_singleton_right]
    split
    · split
      · exact step A m z (by simp [eq]) (by tauto)
      · exact step A m y (by simp [eq]) (by tauto)
    · exact step A m x (by simp [eq]) (by tauto)

def Prescribed : List (Items n) → Strategy n → Prop
  | [],_ => True
  | _::_, .leaf _ => False
  | q::qs, .test p l r => p = q ∧ Prescribed qs l ∧ Prescribed qs r

theorem positive_route {qs : List (Items n)} {s : Strategy n} (a : Prescribed qs s) :
    Profile.upRun qs s := by
  induction qs generalizing s with
  | nil => trivial
  | cons p qs ih =>
    cases s with
    | leaf => contradiction
    | test q l r =>
      rw [Prescribed] at a
      exact And.intro a.1.symm (ih a.2.2)

end GroupCutoff.Strategy.Sparse
