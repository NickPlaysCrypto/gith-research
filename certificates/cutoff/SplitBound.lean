import Frontier
open Cut Finset
namespace GroupCutoff.Strategy

def Split (d m h q : ℕ) : Prop := ∃ a : ℕ,
    2 * (4^q * a.choose (d-q)) ≤ 2^h ∧
    2 * (4^q * ((m-q).choose (d-q) - a.choose (d-q))) ≤ 2^h

theorem actual_split {d m h : ℕ} (a : Fits d m (h+1)) (hd : 0 < d) (dm : d < m) :
    Split d m (h+1) 0 := by
  obtain ⟨n,U,s,rfl,hh,ok⟩ := a
  cases s with
  | leaf g =>
    have := depth_pos (show Fits d U.card 0 from ⟨n,U,leaf g,rfl,le_rfl,ok⟩) hd dm
    omega
  | test pool l r =>
    simp only [height] at hh
    obtain ⟨left,right⟩ := first_pool_capacity pool l r (U.powersetCard d) h
      (by omega) (by omega) (fun A ha => ok _ (mem_powersetCard.mp ha).1 (mem_powersetCard.mp ha).2)
    have e : ((U.powersetCard d).filter fun A => Disjoint A pool) = (U \ pool).powersetCard d := by
      ext A
      simp only [mem_filter,mem_powersetCard,subset_sdiff]
      tauto
    have total := card_filter_add_card_filter_not (s := U.powersetCard d) (fun A => Disjoint A pool)
    rw [e,card_powersetCard] at left
    rw [e,card_powersetCard,card_powersetCard] at total
    refine ⟨(U \ pool).card,?_,?_⟩ <;> simp only [Nat.sub_zero,pow_zero,one_mul,pow_succ'] <;> omega

theorem virtual_split {d m h : ℕ} (a : Fits d m h) (dm : d < m) (short : h < m-1)
    (q : ℕ) (qd : q+1 < d) : Split d m h q := by
  induction h using Nat.strong_induction_on generalizing d m q with
  | h h ih =>
    have z := depth_pos a (by omega) dm
    have gap : d+1 < m := by
      by_contra! he
      have := one_negative a (by omega)
      omega
    obtain _|h := h
    · omega
    obtain _|q := q
    · exact actual_split a (by omega) dm
    rcases branches a (by omega) dm with b | ⟨b,c⟩ | ⟨hz,b⟩
    · obtain ⟨k,hk,ck⟩ := ih _ (by omega) b dm (by omega) _ qd
      have step : 2^h ≤ (2:ℕ)^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨k,hk.trans step,ck.trans step⟩
    · have no := weight_bound b (by omega) (by omega) (q+1) (by omega)
      have yes := weight_bound c (by omega) (by omega) (q+1) (by omega)
      have eq := pascalW d m (q+1) (by omega) dm
      unfold W at no yes eq
      refine ⟨m-1-(q+1), ?_, ?_⟩
      · rw [pow_succ' 2]
        exact Nat.mul_le_mul_left 2 no
      · rw [pow_succ' 2, Nat.mul_sub, eq, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_left 2 yes
    · obtain ⟨k,hk,ck⟩ := ih _ (by omega) b (by omega) (by omega) q (by omega)
      rw [show d-1-q = d-(q+1) by omega] at hk ck
      rw [show m-1-q = m-(q+1) by omega] at ck
      refine ⟨k,?_,?_⟩
      · rw [pow_succ' 4, mul_assoc 4, mul_left_comm 2 4, show h+1=h-1+2 by omega, pow_add,
          mul_comm (2^(h-1))]
        exact Nat.mul_le_mul_left 4 hk
      · rw [pow_succ' 4, mul_assoc 4, mul_left_comm 2 4, show h+1=h-1+2 by omega, pow_add,
          mul_comm (2^(h-1))]
        exact Nat.mul_le_mul_left 4 ck

def bin (m d : ℕ) : ℕ := if d ≤ m then m.factorial / (d.factorial * (m-d).factorial) else 0

theorem bin_eq (m d : ℕ) : bin m d = m.choose d := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def splitTest (d m q k : ℕ) : Bool :=
  decide (q+1 < d ∧ d < m ∧
    2^(m-2) < 2*(4^q * bin (k+1) (d-q)) ∧
    2^(m-2) < 2*(4^q * (bin (m-q) (d-q) - bin k (d-q))))

theorem test_proves {d m q k : ℕ} (t : splitTest d m q k = true) : Exact d m := by
  unfold splitTest at t
  obtain ⟨qd,dm,a,b⟩ := of_decide_eq_true t
  simp only [bin_eq] at a b
  apply optimal
  intro s hs
  by_contra! short
  have ex : Fits d m (m-2) := ⟨m,univ,s,by simp,by omega,fun A _ ha => hs A ha⟩
  obtain ⟨z,no,yes⟩ := virtual_split ex dm (by omega) q qd
  by_cases h : k+1 ≤ z
  · exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      (Nat.choose_le_choose _ h))).trans no)) a
  · have g := Nat.choose_le_choose (d-q) (show z ≤ k by omega)
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_left g _))).trans yes)) b

#print axioms test_proves
end GroupCutoff.Strategy
