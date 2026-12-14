import Result269
import MoreFinish
import Screen270
namespace GroupCutoff.Strategy.Next
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solved : Compact.AllExact closed := (Compact.push More.exact_20_54 (Compact.push More.exact_23_62 (Compact.push More.exact_26_70 (Compact.push More.exact_30_81 (Compact.push More.exact_33_89 (Compact.push More.exact_36_97 (Compact.push More.exact_39_105 (Compact.push More.exact_40_108 (Compact.push More.exact_42_113 (Compact.push More.exact_43_116 (Compact.push More.exact_46_124 (Compact.push More.exact_49_132 Compact.empty))))))))))))

theorem expanded (d n : ℕ) (hd : 0 < d) (hn : d < n) (ratio : 10*n ≤ 27*d)
    (range : d < 50 ∨ 171*n < 460*d) : Exact d n := by
  by_cases k : 171*n < 460*d
  · exact Compact.strict d n hd hn k
  by_cases mem : (d,n) ∈ exceptions
  · apply solved (d,n)
    rw [← covers]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true ⟨Nat.le_of_not_lt k,range⟩⟩
  · exact upto270 d n hd hn ratio mem

theorem small270 (d n : ℕ) (hd : 0 < d) (hn : d < n)
    (b : d < 50) (ratio : 10*n ≤ 27*d) : Exact d n :=
  expanded d n hd hn ratio (.inl b)

theorem strict (d n : ℕ) (hd : 0 < d) (hn : d < n)
    (ratio : 171*n < 460*d) : Exact d n :=
  expanded d n hd hn (by omega) (.inr ratio)
#print axioms small270
#print axioms strict
end GroupCutoff.Strategy.Next
