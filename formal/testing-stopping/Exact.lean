import Rate
open Finset
namespace GroupCutoff.Strategy.Global

/-- Leaving j unfixed marks among a sites. -/
def term (a d j : ℕ) := 2^(d-j) * a.choose j

theorem term_ratio (a d j : ℕ) (lt : j < d) :
    term a d (j+1) * (2*(j+1)) = term a d j * (a-j) := by
  unfold term
  rw [show d-j = d-(j+1)+1 by omega,pow_succ,mul_assoc (2^(d-(j+1))*2),
      ← Nat.choose_succ_right_eq]
  ring

theorem peak (a d j b : ℕ) (jd : j ≤ d) (bd : b ≤ d)
    (lo : 3*b ≤ a+1) (hi : a ≤ 3*b+2) : term a d j ≤ term a d b := by
  rcases le_total j b with jb|bj
  · clear hi
    induction b, jb using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      apply (ih (by omega) (by omega)).trans
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(i+1) by omega)
      rw [term_ratio a d i (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
  · induction j, bj using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(i+1) by omega)
      rw [term_ratio a d i (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem binom_split (a j : ℕ) (small : 2*j ≤ a) :
    (a+1).choose j ≤ 2*a.choose j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.choose_succ_succ,two_mul]
    exact Nat.add_le_add_right (Nat.choose_le_succ_of_lt_half_left (by omega)) _

theorem later (n m l j : ℕ) (ml : m ≤ l) (room : 2*j+l ≤ n) :
    2^m * (n-m).choose j ≤ 2^l * (n-l).choose j := by
  induction l, ml using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    apply (ih (by omega)).trans
    rw [pow_succ,mul_assoc,show n-i=n-(i+1)+1 by omega]
    exact Nat.mul_le_mul_left _ (binom_split _ _ (by omega))

/-- A necessary inequality with no unknown intermediate slice parameters. -/
theorem peak_bound {n h k d l b : ℕ} {F : Finset (Items n)}
    (layer : ∀ X ∈ F, X.card = d) (proof : Deny F h k) (kl : k ≤ l)
    (room : 2*d+l ≤ n) (bd : b ≤ d) (lo : 3*b ≤ n-l+1) (hi : n-l ≤ 3*b+2) :
    2^h < 2^(l+(d-b)) * (n-l).choose b := by
  have cut : slice F univ ∅ d :=
    fun X hx => ⟨empty_subset _,subset_univ _,layer X hx⟩
  obtain ⟨m,r,u,mk,_,rd,_,_,pay,gt⟩ := singleton_bound proof cut
  rw [card_empty,card_fin] at pay
  apply gt.trans_le
  calc
    _ ≤ 2^(m+r) * (n-m).choose (d-r) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ = 2^r * (2^m * (n-m).choose (d-r)) := by rw [add_comm m,pow_add,mul_assoc]
    _ ≤ 2^r * (2^l * (n-l).choose (d-r)) :=
      Nat.mul_le_mul_left _ (later _ _ _ _ (by omega) (by omega))
    _ = 2^l * term (n-l) d (d-r) := by
      unfold term
      rw [show d-(d-r) = r by omega,mul_left_comm]
    _ ≤ 2^l * term (n-l) d b := Nat.mul_le_mul_left _ (peak _ _ _ _ (by omega) bd lo hi)
    _ = _ := by unfold term; rw [pow_add,mul_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem peak_estimate : 2^(597+(1000-801)) * ((3002:ℕ)-597).choose 801 ≤ (2:ℕ)^2998 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem thousand_sharp {F : Finset (Items 3002)} {k : ℕ}
    (layer : ∀ X ∈ F, X.card = 1000) (proof : Deny F 2998 k) : 598 ≤ k := by
  by_contra! low
  have gt := peak_bound (l := 597) (b := 801) layer proof (by omega)
    (by decide) (by decide) (by decide) (by decide)
  exact (Nat.not_lt_of_le peak_estimate) gt

-- At 598 splits the numerical necessary condition can hold.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem peak_crossing :
    (2:ℕ)^2998 < 2^(598+(1000-801)) * ((3002:ℕ)-598).choose 801 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

end GroupCutoff.Strategy.Global
