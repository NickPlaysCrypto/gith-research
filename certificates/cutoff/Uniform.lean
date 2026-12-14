import Boundary
import Strict
namespace GroupCutoff.Strategy
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def additional : List (ℕ × ℕ) := [(10, 27), (13, 35), (15, 40), (18, 48), (21, 56), (24, 64), (27, 72), (30, 80), (33, 88), (36, 96), (39, 104), (42, 112), (45, 120), (48, 128), (51, 136), (54, 144)]

theorem additional_sound (x : ℕ × ℕ) (hx : x ∈ additional) : Exact x.1 x.2 := by
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact_10_27
  · exact exact_13_35
  · exact exact_15_40
  · exact exact_18_48
  · exact exact_21_56
  · exact exact_24_64
  · exact exact_27_72
  · exact exact_30_80
  · exact exact_33_88
  · exact exact_36_96
  · exact exact_39_104
  · exact exact_42_112
  · exact exact_45_120
  · exact exact_48_128
  · exact exact_51_136
  · exact exact_54_144

def pending := openPairs.filter fun x => !additional.contains x
theorem pending_facts :
    pending.length = 765 ∧
    (pending.all fun z => decide (179*z.1 ≤ 67*z.2 ∧ z.1 ≤ 540)) = true := by
  decide +kernel

theorem extended (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 10*n ≤ 27*d)
    (outside : (d,n) ∉ pending) : Exact d n := by
  by_cases hit : (d,n) ∈ additional
  · exact additional_sound _ hit
  apply exact_270 d n hd hn hr
  intro mem
  apply outside
  exact List.mem_filter.mpr ⟨mem,by simp [hit]⟩

theorem strict_179_67 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 67*n < 179*d) :
    Exact d n := by
  apply extended _ _ hd hn (by omega)
  intro mem
  have b := List.all_eq_true.mp pending_facts.2 _ mem
  change decide (179*d ≤ 67*n ∧ d ≤ 540) = true at b
  have := of_decide_eq_true b
  omega

theorem inclusive_267 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 100*n ≤ 267*d) :
    Exact d n := strict_179_67 d n hd hn (by omega)
#print axioms inclusive_267
#print axioms extended
end GroupCutoff.Strategy
