import Final
namespace GroupCutoff.Strategy
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem band : (openPairs.all fun z => decide (8*z.1 ≤ 3*z.2 ∧ z.1 ≤ 540)) = true := by
  decide +kernel

theorem strict_eight_thirds (d n : ℕ) (hd : 0 < d) (hn : d < n) (h : 3*n < 8*d) :
    Exact d n := by
  apply exact_270 d n hd hn (by omega)
  intro mem
  have b := List.all_eq_true.mp band _ mem
  change decide (8*d ≤ 3*n ∧ d ≤ 540) = true at b
  have := of_decide_eq_true b
  omega

theorem improved_large (d n : ℕ) (hd : 541 ≤ d) (hn : d < n) (h : 10*n ≤ 27*d) :
    Exact d n := by
  apply exact_270 d n (by omega) hn h
  intro mem
  have b := List.all_eq_true.mp band _ mem
  change decide (8*d ≤ 3*n ∧ d ≤ 540) = true at b
  have := of_decide_eq_true b
  omega

theorem inclusive_cutoff : ∃ a b : ℕ, 0 < b ∧ 21*b < 8*a ∧
    ∀ d n : ℕ, 0 < d → d < n → b*n ≤ a*d → Exact d n :=
  ⟨1333,500,by decide,by decide,fun d n hd hn h => strict_eight_thirds d n hd hn (by omega)⟩

#print axioms strict_eight_thirds
#print axioms improved_large
#print axioms inclusive_cutoff
end GroupCutoff.Strategy
