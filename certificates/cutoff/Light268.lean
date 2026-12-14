import Second
import SmallFinish
namespace GroupCutoff.Strategy.Small
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def closed : List (ℕ × ℕ) := [(25, 67), (28, 75), (31, 83), (34, 91), (37, 99), (40, 107), (43, 115), (46, 123), (49, 131), (50, 134), (52, 139), (53, 142), (56, 150), (59, 158), (62, 166), (65, 174), (68, 182), (75, 201), (78, 209)]
theorem solved (x : ℕ × ℕ) (e : x ∈ closed) : Exact x.1 x.2 := by
  simp only [closed,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact_25_67
  · exact exact_28_75
  · exact exact_31_83
  · exact exact_34_91
  · exact exact_37_99
  · exact exact_40_107
  · exact exact_43_115
  · exact exact_46_123
  · exact exact_49_131
  · exact exact_50_134
  · exact exact_52_139
  · exact exact_53_142
  · exact exact_56_150
  · exact exact_59_158
  · exact exact_62_166
  · exact exact_65_174
  · exact exact_68_182
  · exact exact_75_201
  · exact exact_78_209

theorem covers : (exceptions.filter fun p => decide (97*p.2 < 260*p.1)) = closed := by
  decide +kernel

theorem strict (d n : ℕ) (hd : 0 < d) (hn : d < n) (h : 97*n < 260*d) : Exact d n := by
  by_cases mem : (d,n) ∈ exceptions
  · apply solved (d,n)
    rw [← covers]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true h⟩
  · exact upto270 d n hd hn (by omega) mem

theorem inclusive_268 (d n : ℕ) (hd : 0 < d) (hn : d < n)
    (h : 25*n ≤ 67*d) : Exact d n := strict d n hd hn (by omega)
#print axioms strict
#print axioms inclusive_268
end GroupCutoff.Strategy.Small
