import Branches
import Weights
open Cut
namespace GroupCutoff.Strategy

theorem one_negative {d m h : ℕ} (a : Fits d m h) (hm : m = d+1) : d ≤ h := by
  induction h using Nat.strong_induction_on generalizing d m with
  | h h ih =>
    by_cases low : d ≤ 1
    · by_cases z : d = 0
      · omega
      have := depth_pos a (by omega) (by omega)
      omega
    have z := depth_pos a (by omega) (by omega)
    obtain _|h := h
    · omega
    rcases branches a (by omega) (by omega) with b | ⟨_,b⟩ | ⟨_,b⟩
    · have := ih _ (by omega) b hm
      omega
    · have := ih _ (by omega) b (by omega)
      omega
    · have := ih _ (by omega) b (by omega)
      omega

theorem pascalW (d m q : ℕ) (h : q < d) (hd : d < m) :
    W d m q = W (d-1) (m-1) q + W d (m-1) q := by
  unfold W
  rw [← Nat.mul_add, show d-q = d-1-q+1 by omega, ← Nat.choose_succ_succ',
    show m-1-q+1 = m-q by omega]

theorem dropW (d m q : ℕ) (_h : q < d) (hd : d+1 < m) (e : d = q+1) :
    W d m q ≤ W d (m-1) q + W d (m-1) q := by
  unfold W
  rw [show d-q=1 by omega, Nat.choose_one_right, Nat.choose_one_right, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A short adaptive decision tree forces the Hu–Hwang–Wang weight bound. -/
theorem weight_bound {d m h : ℕ} (a : Fits d m h) (dm : d < m) (short : h < m-1)
    (q : ℕ) (qd : q < d) : W d m q ≤ 2^h := by
  induction h using Nat.strong_induction_on generalizing d m q with
  | h h ih =>
    obtain _|q := q
    · simpa [W] using capacity a
    have z := depth_pos a (by omega) dm
    have gap : d+1 < m := by
      by_contra! he
      have := one_negative a (by omega)
      omega
    obtain _|h := h
    · omega
    rcases branches a (by omega) dm with b | ⟨b,c⟩ | ⟨hz,b⟩
    · exact (ih _ (by omega) b dm (by omega) _ qd).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · have nb := ih _ (by omega) b (by omega) (by omega) _ qd
      rw [pow_succ,mul_two]
      by_cases eq : d = q+1+1
      · exact (dropW _ _ _ qd gap eq).trans (Nat.add_le_add nb nb)
      · rw [pascalW _ _ _ qd dm]
        exact Nat.add_le_add (ih _ (by omega) c (by omega) (by omega) _ (by omega)) nb
    · have bnd := ih _ (by omega) b (by omega) (by omega) q (by omega)
      have e : W d m (q+1) = 4 * W (d-1) (m-1) q := by
        unfold W
        rw [show m-1-q = m-(q+1) by omega, show d-1-q = d-(q+1) by omega,
          pow_succ', mul_assoc]
      rw [e, show h+1 = h-1+2 by omega, pow_add, mul_comm (2^(h-1))]
      exact Nat.mul_le_mul_left _ bnd

theorem forbid {d n : ℕ} (hd : d < n) (ex : ∃ q, q < d ∧ 2^n < 4*W d n q) :
    RequiresIndividual d n := by
  intro s ok
  by_contra! hs
  obtain ⟨q,hq,w⟩ := ex
  have a : Fits d n s.height :=
    ⟨n,Finset.univ,s,by simp,le_rfl,fun A _ ha => ok A ha⟩
  have b := weight_bound a hd hs _ hq
  have b' : 4*2^s.height ≤ 2^n := by
    rw [mul_comm, show (4 : ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_lt.mpr ((Nat.mul_le_mul_left 4 b).trans b') w

theorem dense {d n : ℕ} (hd : d < n) (h : n ≤ 2*d) :
    ∃ q, q < d ∧ 2^n < 4*W d n q := by
  refine ⟨d-1,by omega,?_⟩
  unfold W
  rw [show d-(d-1)=1 by omega, Nat.choose_one_right, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ d), show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h)
    (by have hh : 1 < n-(d-1) := by omega
        simpa using Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(2*d)))

theorem downward {d n q : ℕ} (h : 2*d ≤ n) (hq : q < d) :
    W d (n+1) q ≤ 2 * W d n q := by
  unfold W
  rw [show n+1-q = n-q+1 by omega, show d-q = d-q-1+1 by omega, Nat.choose_succ_succ']
  have hc := Nat.choose_le_succ_of_lt_half_left (n := n-q) (r := d-q-1) (by omega)
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [two_mul]
  exact Nat.add_le_add_right hc _

theorem descend {d m : ℕ} (ex : ∃ q, q < d ∧ 2^m < 4*W d m q)
    (n : ℕ) (hd : d < n) (hn : n ≤ m) : ∃ q, q < d ∧ 2^n < 4*W d n q := by
  induction hn with
  | refl => exact ex
  | @step k hk ih =>
    have dk : d < k := hd.trans_le hk
    apply ih
    by_cases low : k ≤ 2*d
    · exact dense (d := d) (n := k) dk low
    obtain ⟨q,hq,w⟩ := ex
    refine ⟨q,hq,?_⟩
    have a := Nat.mul_le_mul_left 4 (downward (n := k) (by omega) hq)
    rw [mul_left_comm] at a
    rw [pow_succ'] at w
    exact Nat.lt_of_mul_lt_mul_left (w.trans_le a)

theorem large_cutoff (d n : ℕ) (hd : 591 ≤ d) (hn : d < n) (r : 10*n ≤ 27*d) :
    RequiresIndividual d n :=
  forbid hn (descend (tail d hd) n hn (by unfold edge; omega))

#print axioms large_cutoff
end GroupCutoff.Strategy
