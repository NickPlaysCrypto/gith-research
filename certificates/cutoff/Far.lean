import Large
namespace GroupCutoff.Strategy.Beyond
open Cut
set_option maxRecDepth 100000
set_option exponentiation.threshold 12000
set_option maxHeartbeats 0

def horizon (d : ℕ) := 2701*d/1000
def offset (d : ℕ) := (4*d-horizon d)/3

theorem jump : 2^3171 ≤ W 1174 3171 508 := by
  apply le_trans _ (fast 1174 3171 508 (by decide)).symm.le
  decide +kernel

def valid (d : ℕ) : Bool :=
  decide (2^(horizon d) < 4 * fastW d (horizon d) (offset d))

theorem initial : ((List.range 1174).all fun i => valid (i+680)) = true := by
  decide +kernel

theorem tail (d : ℕ) (hd : 680 ≤ d) :
    ∃ q, q < d ∧ 2^(horizon d) < 4 * W d (horizon d) q := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 1854
    · refine ⟨offset d, by unfold offset horizon; omega, ?_⟩
      have h₁ := List.all_eq_true.mp initial (d-680) (List.mem_range.mpr (by omega))
      change valid (d-680+680) = true at h₁
      rw [Nat.sub_add_cancel hd] at h₁
      rw [fast _ _ _ (by unfold horizon; omega)]
      exact of_decide_eq_true h₁
    · obtain ⟨q,hq,hW⟩ := ih (d-1174) (by omega) (by omega)
      apply descend (m := horizon (d-1174)+3171) _ _ (by unfold horizon; omega) (by unfold horizon; omega)
      refine ⟨q+508, by omega, ?_⟩
      have grow := combine (d-1174) (horizon (d-1174)) q 1174 3171 508
        (by unfold horizon; omega) hq.le (by decide) (by decide)
      rw [show d-1174+1174 = d by omega] at grow
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 4 grow)
      rw [pow_add, ← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hW
        (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^3171)) (Nat.mul_le_mul_left _ jump)

theorem far (d n : ℕ) (hd : 680 ≤ d) (hn : d < n) (ratio : 1000*n ≤ 2701*d) :
    RequiresIndividual d n := forbid hn (descend (tail d hd) n hn (by unfold horizon; omega))
end GroupCutoff.Strategy.Beyond
