import Uniform
import Extra
namespace GroupCutoff.Strategy
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def moreKnown : List (ℕ × ℕ) := [(55, 147), (58, 155), (61, 163), (64, 171), (67, 179), (71, 190), (74, 198), (77, 206), (80, 214), (81, 217), (84, 225), (87, 233), (90, 241), (93, 249), (100, 268), (103, 276)]

theorem moreKnown_sound (x : ℕ × ℕ) (hx : x ∈ moreKnown) : Exact x.1 x.2 := by
  simp only [moreKnown,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact_55_147
  · exact exact_58_155
  · exact exact_61_163
  · exact exact_64_171
  · exact exact_67_179
  · exact exact_71_190
  · exact exact_74_198
  · exact exact_77_206
  · exact exact_80_214
  · exact exact_81_217
  · exact exact_84_225
  · exact exact_87_233
  · exact exact_90_241
  · exact exact_93_249
  · exact exact_100_268
  · exact exact_103_276

def exceptions := pending.filter fun x => !(decide (x.1 ≤ 103) && moreKnown.contains x)
theorem exceptions_facts :
    exceptions.length = 749 ∧
    (exceptions.all fun z => decide (139*z.1 ≤ 52*z.2 ∧ z.1 ≤ 540)) = true := by
  decide +kernel

theorem upto270 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 10*n ≤ 27*d)
    (outside : (d,n) ∉ exceptions) : Exact d n := by
  by_cases hit : (d,n) ∈ moreKnown
  · exact moreKnown_sound _ hit
  apply extended d n hd hn hr
  intro mem
  apply outside
  exact List.mem_filter.mpr ⟨mem,by simp [hit]⟩

theorem strict_139_52 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 52*n < 139*d) :
    Exact d n := by
  apply upto270 _ _ hd hn (by omega)
  intro mem
  have b := List.all_eq_true.mp exceptions_facts.2 _ mem
  change decide (139*d ≤ 52*n ∧ d ≤ 540) = true at b
  have := of_decide_eq_true b
  omega

theorem inclusive_2673 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 1000*n ≤ 2673*d) :
    Exact d n := strict_139_52 d n hd hn (by omega)
#print axioms inclusive_2673
#print axioms upto270
end GroupCutoff.Strategy
