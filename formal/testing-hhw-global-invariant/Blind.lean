import History
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open Finset
namespace GroupCutoff.Strategy.Exchange

/-- Number of candidates before learning even the triple. -/
def population (d : ℕ) := (3*d+2).choose d

theorem fact (d : ℕ) :
    population d * d.factorial * (2*d+2).factorial = (3*d+2).factorial := by
  have e := Nat.choose_mul_factorial_mul_factorial (show d ≤ 3*d+2 by omega)
  rw [show 3*d+2-d = 2*d+2 by omega] at e
  exact e

theorem growth (d : ℕ) : population (d+1) ≤ 8 * population d := by
  have f := fact (d+1)
  rw [show 2*(d+1)+2 = 2*d+2+1+1 by omega,
      show 3*(d+1)+2 = 3*d+2+1+1+1 by omega] at f
  rw [Nat.factorial_succ d,Nat.factorial_succ (2*d+2+1),Nat.factorial_succ (2*d+2),
      Nat.factorial_succ (3*d+2+1+1),Nat.factorial_succ (3*d+2+1),Nat.factorial_succ (3*d+2),
      ← fact d] at f
  have ratio : (3*d+5)*(3*d+4)*(3*d+3) ≤ 8*(d+1)*(2*d+4)*(2*d+3) := by
    apply Nat.le.intro (k := (d+1)*(5*d^2+31*d+36))
    ring
  let K := (d+1).factorial * (2*d+4).factorial
  have pos : 0 < K := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_right _ pos
  dsimp [K]
  rw [Nat.factorial_succ d,Nat.factorial_succ (2*d+3),Nat.factorial_succ (2*d+2)]
  calc
    _ = (3*d+5)*(3*d+4)*(3*d+3) * (population d * d.factorial * (2*d+2).factorial) := by
      rw [← Nat.mul_assoc (population (d+1)),f]
      ring
    _ ≤ _ := by
      convert Nat.mul_le_mul_right (population d * d.factorial * (2*d+2).factorial) ratio using 1
      ring

set_option maxHeartbeats 0 in
theorem all_from_seven (d : ℕ) (hd : 7 ≤ d) : population d ≤ 2^(3*d-3) := by
  induction d, hd using Nat.le_induction with
  | base => decide +kernel
  | succ d hd ih =>
    apply (growth d).trans
    rw [show 3*(d+1)-3 = 3+(3*d-3) by omega,pow_add]
    exact Nat.mul_le_mul_left 8 ih

theorem triple_size (d : ℕ) (B : Items (3*d+2)) (hb : B.card = 3) :
    (family univ d [B]).card = population d - (3*d-1).choose d := by
  rw [count_hit, family, family,card_powersetCard,card_powersetCard,
      card_sdiff_of_subset (subset_univ _),hb,card_fin]
  rw [show 3*d+2-3 = 3*d-1 by omega]
  rfl

set_option maxHeartbeats 0 in
theorem from_six (d : ℕ) (hd : 6 ≤ d) (B : Items (3*d+2)) (hb : B.card = 3) :
    (family univ d [B]).card ≤ 2^(3*d-3) := by
  rw [triple_size d B hb]
  by_cases e : d = 6
  · subst d; decide +kernel
  exact (Nat.sub_le _ _).trans (all_from_seven d (by omega))

/-- At a purported height 3d-2, both children of every first query
pass the elementary cardinality test, including degenerate queries. -/
theorem blind (d : ℕ) (hd : 6 ≤ d) (B Q : Items (3*d+2)) (hb : B.card = 3) :
    (family (univ \ Q) d [B]).card ≤ 2^(3*d-3) ∧
    (family univ d [Q,B]).card ≤ 2^(3*d-3) := by
  have cap := from_six d hd B hb
  rw [← absent, show family univ d [Q,B] = (family univ d [B]).filter (fun A => ¬ Disjoint A Q) from rfl]
  exact ⟨(card_filter_le _ _).trans cap,(card_filter_le _ _).trans cap⟩

set_option maxHeartbeats 0 in
theorem five (B : Items 17) (hb : B.card = 3) :
    2^12 + 1 < (family univ 5 [B]).card := by
  rw [triple_size 5 B hb]
  decide +kernel
end GroupCutoff.Strategy.Exchange
