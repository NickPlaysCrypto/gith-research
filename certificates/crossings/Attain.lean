import Split
open Finset
namespace GroupCutoff.Strategy.Reserve.Box
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def sibling : Strategy 11 := (.test {9,10} (.test {5} (.test {2} (.test {4} (.leaf {0,1,3}) (.test {3} (.leaf {0,1,4}) (.test {1} (.leaf {0,3,4}) (.leaf {1,3,4})))) (.test {4} (.test {1} (.leaf {0,2,3}) (.leaf {1,2,3})) (.test {1,3} (.leaf {0,2,4}) (.test {3} (.leaf {1,2,4}) (.leaf {2,3,4}))))) (.test {2} (.test {4} (.test {3} (.leaf {0,1,5}) (.test {1} (.leaf {0,3,5}) (.leaf {1,3,5}))) (.test {1} (.leaf {0,4,5}) (.leaf {1,4,5}))) (.test {3,4} (.test {1} (.leaf {0,2,5}) (.leaf {1,2,5})) (.test {4} (.leaf {2,3,5}) (.leaf {2,4,5}))))) (.test {10} (.test {2,5} (.test {4} (.test {1} (.leaf {0,3,9}) (.leaf {1,3,9})) (.test {1} (.leaf {0,4,9}) (.leaf {1,4,9}))) (.test {5} (.test {4} (.leaf {2,3,9}) (.leaf {2,4,9})) (.test {1,2} (.leaf {0,5,9}) (.test {2} (.leaf {1,5,9}) (.leaf {2,5,9}))))) (.test {2,5} (.test {4} (.test {1} (.leaf {0,3,10}) (.leaf {1,3,10})) (.test {1} (.leaf {0,4,10}) (.leaf {1,4,10}))) (.test {5} (.test {4} (.leaf {2,3,10}) (.leaf {2,4,10})) (.test {1,2} (.leaf {0,5,10}) (.test {2} (.leaf {1,5,10}) (.leaf {2,5,10})))))))
def parent : Strategy 11 := .test {6,7,8} sibling combined

def part0 : Blocks 11 := {{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,9}}
def part1 : Blocks 11 := {{0,3,10},{0,4,5},{0,4,9},{0,4,10},{0,5,9},{0,5,10},{1,2,3},{1,2,4},{1,2,5}}
def part2 : Blocks 11 := {{1,3,4},{1,3,5},{1,3,9},{1,3,10},{1,4,5},{1,4,9},{1,4,10},{1,5,9},{1,5,10}}
def part3 : Blocks 11 := {{2,3,4},{2,3,5},{2,3,9},{2,3,10},{2,4,5},{2,4,9},{2,4,10},{2,5,9},{2,5,10}}
theorem part_ok0 : ∀ A ∈ part0, sibling.result A = A := by decide +kernel
theorem part_ok1 : ∀ A ∈ part1, sibling.result A = A := by decide +kernel
theorem part_ok2 : ∀ A ∈ part2, sibling.result A = A := by decide +kernel
theorem part_ok3 : ∀ A ∈ part3, sibling.result A = A := by decide +kernel

theorem full : missed = part0 ∪ part1 ∪ part2 ∪ part3 := by decide +kernel

theorem negSix : sibling.height = 6 ∧ ∀ A ∈ missed, sibling.result A = A := by
  refine ⟨by decide,?_⟩
  intro A ha
  rw [full] at ha
  simp only [mem_union] at ha
  rcases ha with ((a|b)|c)|d
  · exact part_ok0 _ a
  · exact part_ok1 _ b
  · exact part_ok2 _ c
  · exact part_ok3 _ d

theorem parentSeven : parent.height = 7 ∧ ∀ A ∈ before, parent.result A = A := by
  refine ⟨by rw [parent,height,negSix.1,five.1]; decide,?_⟩
  intro A a
  rw [parent,result]
  split
  · rename_i h
    apply negSix.2
    have mem : A ∈ before.filter (fun x => Disjoint x ({6,7,8} : Items 11)) := mem_filter.mpr ⟨a,h⟩
    unfold before at mem
    rw [absent] at mem
    exact mem
  · rename_i h
    apply five.2
    simp only [cases3,before,family_iff,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at a ⊢
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,h⟩

theorem nearest : (before.filter fun A => Disjoint A ({0,6} : Items 11)).card = 33 := by
  decide +kernel
end GroupCutoff.Strategy.Reserve.Box
