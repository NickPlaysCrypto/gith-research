import Large
namespace GroupCutoff.Strategy.NextRatio
open Cut
set_option maxRecDepth 100000
set_option exponentiation.threshold 12000
set_option maxHeartbeats 0

def horizon (d : ℕ) := 262*d/97
def offset (d : ℕ) := (4*d-horizon d)/3

theorem jump : 2^3217 ≤ W 1191 3217 515 := by
  apply le_trans _ (fast 1191 3217 515 (by decide)).symm.le
  decide +kernel

def valid (d : ℕ) : Bool :=
  decide (2^(horizon d) < 4 * fastW d (horizon d) (offset d))

theorem initial : ((List.range 1191).all fun i => valid (i+690)) = true := by
  decide +kernel

theorem tail (d : ℕ) (hd : 690 ≤ d) :
    ∃ q, q < d ∧ 2^(horizon d) < 4 * W d (horizon d) q := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 1881
    · refine ⟨offset d, by unfold offset horizon; omega, ?_⟩
      have h₁ := List.all_eq_true.mp initial (d-690) (List.mem_range.mpr (by omega))
      change valid (d-690+690) = true at h₁
      rw [Nat.sub_add_cancel hd] at h₁
      rw [fast _ _ _ (by unfold horizon; omega)]
      exact of_decide_eq_true h₁
    · obtain ⟨q,hq,hW⟩ := ih (d-1191) (by omega) (by omega)
      apply descend (m := horizon (d-1191)+3217) _ _ (by unfold horizon; omega) (by unfold horizon; omega)
      refine ⟨q+515, by omega, ?_⟩
      have grow := combine (d-1191) (horizon (d-1191)) q 1191 3217 515
        (by unfold horizon; omega) hq.le (by decide) (by decide)
      rw [show d-1191+1191 = d by omega] at grow
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 4 grow)
      rw [pow_add, ← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hW
        (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^3217)) (Nat.mul_le_mul_left _ jump)

theorem far (d n : ℕ) (hd : 690 ≤ d) (hn : d < n) (ratio : 97*n ≤ 262*d) :
    RequiresIndividual d n := forbid hn (descend (tail d hd) n hn (by unfold horizon; omega))
end GroupCutoff.Strategy.NextRatio
