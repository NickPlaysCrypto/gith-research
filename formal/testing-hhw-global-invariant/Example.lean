import Ledger
open Finset
namespace GroupCutoff.Strategy.Global

def core6 : Items 6 := {0,1,2,3,4}
def tags6 : Finset (Items 6) := {∅,{5}}
def inputs6 := family (univ : Items 6) 4 [{0,1},{2,3}]
def weights6 (y : Items 6) := if y = ∅ then 3 else 2

set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem example_count : inputs6.card = 13 := by decide +kernel

theorem example_robust : Robust inputs6 core6 tags6 2 weights6 := by
  have test : ∀ y ∈ tags6, ∀ T ∈ core6.powerset, T.card ≤ 2 →
      weights6 y ≤ (pool inputs6 core6 y T).card := by decide +kernel
  exact fun y hy T ht => test y hy T (mem_powerset.mpr ht)

theorem example_weight : Cert inputs6 20 := by
  have e : 2^2 * ∑ y ∈ tags6, weights6 y = 20 := by decide +kernel
  rw [← e]
  exact .fibre example_robust

theorem example_depth (s : Strategy 6) (ok : solves s inputs6) : 4 < s.height :=
  exclude example_weight (by decide) s ok

end GroupCutoff.Strategy.Global
