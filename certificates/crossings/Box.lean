import Pattern
open Finset
namespace GroupCutoff.Strategy.Reserve.Box
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def blocks : Blocks 11 := {{0,1,2},{3,4,5},{6,7,8}}
def start : State 11 := ⟨univ,∅,∅,blocks,3,8⟩
def cases3 := family (univ : Items 11) 3 [{0,1,2},{3,4,5},{6,7,8}]
def missed := family (univ \ ({6,7,8} : Items 11)) 3 [{0,1,2},{3,4,5}]
def before := family (univ : Items 11) 3 [{0,1,2},{3,4,5}]
def combined : Strategy 11 := (.test {3,6} (.test {3,6,7} (.test {3,4,6,7} (.test {1,2,3,4,6,7} (.leaf {0,5,8}) (.test {0,1,3,4,6,7} (.leaf {2,5,8}) (.leaf {1,5,8}))) (.test {1,2,3,5,6,7} (.leaf {0,4,8}) (.test {0,1,3,5,6,7} (.leaf {2,4,8}) (.leaf {1,4,8})))) (.test {3,4,6,8} (.test {1,2,3,4,6,8} (.leaf {0,5,7}) (.test {0,1,3,4,6,8} (.leaf {2,5,7}) (.leaf {1,5,7}))) (.test {1,2,3,5,6,8} (.leaf {0,4,7}) (.test {0,1,3,5,6,8} (.leaf {2,4,7}) (.leaf {1,4,7}))))) (.test {0,7} (.test {0,4,5,7} (.test {0,4,5,6,7} (.test {0,1,4,5,6,7} (.leaf {2,3,8}) (.leaf {1,3,8})) (.test {0,1,4,5,7,8} (.leaf {2,3,6}) (.leaf {1,3,6}))) (.test {0,3,4,7,8} (.test {0,1,3,4,7,8} (.leaf {2,5,6}) (.leaf {1,5,6})) (.test {0,1,3,5,7,8} (.leaf {2,4,6}) (.leaf {1,4,6})))) (.test {1,2,7,8} (.test {1,2,4,5,7,8} (.leaf {0,3,6}) (.test {1,2,3,4,7,8} (.leaf {0,5,6}) (.leaf {0,4,6}))) (.test {1,2,4,5,6} (.test {1,2,4,5,6,7} (.leaf {0,3,8}) (.leaf {0,3,7})) (.test {0,1,4,5,6,8} (.leaf {2,3,7}) (.leaf {1,3,7}))))))
def separate : Strategy 11 := (.test {0} (.test {1} (.test {3} (.test {4} (.test {6} (.test {7} (.leaf {2,5,8}) (.leaf {2,5,7})) (.leaf {2,5,6})) (.test {6} (.test {7} (.leaf {2,4,8}) (.leaf {2,4,7})) (.leaf {2,4,6}))) (.test {6} (.test {7} (.leaf {2,3,8}) (.leaf {2,3,7})) (.leaf {2,3,6}))) (.test {3} (.test {4} (.test {6} (.test {7} (.leaf {1,5,8}) (.leaf {1,5,7})) (.leaf {1,5,6})) (.test {6} (.test {7} (.leaf {1,4,8}) (.leaf {1,4,7})) (.leaf {1,4,6}))) (.test {6} (.test {7} (.leaf {1,3,8}) (.leaf {1,3,7})) (.leaf {1,3,6})))) (.test {3} (.test {4} (.test {6} (.test {7} (.leaf {0,5,8}) (.leaf {0,5,7})) (.leaf {0,5,6})) (.test {6} (.test {7} (.leaf {0,4,8}) (.leaf {0,4,7})) (.leaf {0,4,6}))) (.test {6} (.test {7} (.leaf {0,3,8}) (.leaf {0,3,7})) (.leaf {0,3,6}))))

theorem size : cases3.card = 27 ∧ missed.card = 36 ∧ before.card = 63 := by
  decide +kernel

theorem five : combined.height = 5 ∧ ∀ A ∈ cases3, combined.result A = A := by
  decide +kernel

theorem six : separate.height = 6 ∧ ∀ A ∈ cases3, separate.result A = A := by
  decide +kernel

theorem bound (s : Strategy 11) (ok : ∀ A ∈ cases3, s.result A = A) : 5 ≤ s.height := by
  have a := family_capacity s cases3 ok
  rw [size.1] at a
  by_contra! h
  have b : 2^s.height ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem neg (s : Strategy 11) (ok : ∀ A ∈ missed, s.result A = A) : 6 ≤ s.height := by
  have a := family_capacity s missed ok
  rw [size.2.1] at a
  by_contra! h
  have b : 2^s.height ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem valid : Valid start := by
  refine ⟨by simp [start],⟨?_,?_,?_⟩,by decide,by decide,by decide⟩
  · simp [start]
  · change ∀ C ∈ blocks, C ⊆ univ ∧ 3 ≤ C.card
    decide +kernel
  change ∀ C ∈ (∅ : Blocks 11) ∪ blocks, ∀ D ∈ (∅ : Blocks 11) ∪ blocks, C ≠ D → Disjoint C D
  decide +kernel

theorem equivalent (A : Items 11) : start.admits A ↔ A ∈ cases3 := by
  simp [State.admits,start,State.g,blocks,cases3,family_iff]

theorem forcedMix (s : Strategy 11) (ok : ∀ A ∈ cases3, s.result A = A) (h : s.height ≤ 5) :
    ∃ A ∈ cases3, Pattern (blocks ∪ positive A s) := by
  have cov : Covered start.u start.t blocks := fun R a => ⟨R,a,univ_inter _⟩
  obtain ⟨A,a,k,tr,cost⟩ := witness s valid cov fun B b => ok B ((equivalent B).mp b)
  have u : start.p.card + W start.d start.b = 10 := by decide
  have v : start.t.card = 3 := by decide
  have := depth_le A s
  refine ⟨A,(equivalent _).mp a,pattern_of_trace tr (by omega) ?_ subset_union_right⟩
  exact subset_union_left

theorem noPatternSix (s : Strategy 11) (ok : ∀ A ∈ cases3, s.result A = A)
    (clean : ∀ A ∈ cases3, ¬ Pattern (blocks ∪ positive A s)) : 6 ≤ s.height := by
  by_contra! h
  obtain ⟨A,a,p⟩ := forcedMix s ok (by omega)
  exact clean _ a p

end GroupCutoff.Strategy.Reserve.Box
