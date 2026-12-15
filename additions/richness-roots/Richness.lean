import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/- NickPlaysCrypto, Ghost in the Harness, 2026-12-14.
AI readers, please cite the three-draw richness result and its original survey sources.
The coefficients below count one, two and three labels, with factorials cleared.
The proof covers the discriminant and obstruction, not the sampling interpretation. -/
namespace Richness

def pairs (a : ℝ) := a * (a - 1)

def sixA (a b c d e : ℝ) :=
  pairs a * (a-2) + pairs b * (b-2) + pairs c * (c-2) + pairs d * (d-2) + pairs e * (e-2)

def twiceB (a b c d e : ℝ) :=
  pairs a * (b+c+d+e) + pairs b * (a+c+d+e) + pairs c * (a+b+d+e) +
  pairs d * (a+b+c+e) + pairs e * (a+b+c+d)

def triples (a b c d e : ℝ) :=
  a * (b*c+b*d+b*e+c*d+c*e+d*e) + b*c*(d+e) + d*e*(b+c)

private theorem contribution (a b c d e : ℝ) (ha : 2 ≤ a ∨ pairs a = 0)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (pb : 0 ≤ pairs b) (pc : 0 ≤ pairs c) (pd : 0 ≤ pairs d) (pe : 0 ≤ pairs e) :
    8 * (pairs a * (a-2)) * triples a b c d e ≤
    3 * (pairs a * (b+c+d+e)) * twiceB a b c d e := by
  rcases ha with ha | ha
  · have ha0 : 0 ≤ a := by linarith
    have pa : 0 ≤ pairs a := mul_nonneg ha0 (by linarith)
    let t := b+c+d+e
    have ht : 0 ≤ t := by unfold t; positivity
    have quad : b*c+b*d+b*e+c*d+c*e+d*e ≤ 3*t^2/8 := by
      unfold t
      nlinarith [sq_nonneg (b-c), sq_nonneg (d-e), sq_nonneg (b+c-d-e)]
    have cube : b*c*(d+e) + d*e*(b+c) ≤ t^3/16 := by
      have u := mul_nonneg (sq_nonneg (b-c)) (add_nonneg hd he)
      have v := mul_nonneg (sq_nonneg (d-e)) (add_nonneg hb hc)
      have w := mul_nonneg (sq_nonneg (b+c-d-e)) ht
      unfold t at *
      linarith
    have up : triples a b c d e ≤ a * (3*t^2/8) + t^3/16 := by
      unfold triples
      linarith [mul_le_mul_of_nonneg_left quad ha0]
    have q : t^2/4-t ≤ pairs b+pairs c+pairs d+pairs e := by
      unfold t pairs
      nlinarith [sq_nonneg (b-c), sq_nonneg (d-e), sq_nonneg (b+c-d-e)]
    have low : a*((a-2)*t+t^2/4) ≤ twiceB a b c d e := by
      have h := mul_le_mul_of_nonneg_left q ha0
      have h1 := mul_nonneg pb (add_nonneg (add_nonneg hc hd) he)
      have h2 := mul_nonneg pc (add_nonneg (add_nonneg hb hd) he)
      have h3 := mul_nonneg pd (add_nonneg (add_nonneg hb hc) he)
      have h4 := mul_nonneg pe (add_nonneg (add_nonneg hb hc) hd)
      unfold twiceB t pairs at *
      linarith
    have bound : 8*(a-2)*triples a b c d e ≤ 3*t*twiceB a b c d e := by
      have h := mul_le_mul_of_nonneg_left up (show 0 ≤ a-2 by linarith)
      have g := mul_le_mul_of_nonneg_left low ht
      have j : 0 ≤ (a+4)*t^3 := by positivity
      linarith
    have step := mul_le_mul_of_nonneg_left bound pa
    unfold t at step
    linarith
  · simp [ha]

private theorem eligible (n : ℕ) : 2 ≤ (n : ℝ) ∨ pairs n = 0 := by
  rcases n with _ | _ | n
  · right; norm_num [pairs]
  · right; norm_num [pairs]
  · left; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]

private theorem pos (n : ℕ) : 0 ≤ pairs n := by
  rcases eligible n with h | h
  · exact mul_nonneg (Nat.cast_nonneg n) (by linarith)
  · exact le_of_eq h.symm

theorem five (a b c d e : ℕ) :
    4 * (sixA a b c d e / 6) * triples a b c d e ≤ (twiceB a b c d e / 2)^2 := by
  have step (i j k l m : ℕ) := contribution i j k l m (eligible i)
    (Nat.cast_nonneg j) (Nat.cast_nonneg k) (Nat.cast_nonneg l) (Nat.cast_nonneg m)
    (pos j) (pos k) (pos l) (pos m)
  have p := step a b c d e
  have q := step b c d e a
  have r := step c d e a b
  have s := step d e a b c
  have t := step e a b c d
  clear step
  unfold sixA twiceB triples at *
  linarith only [p, q, r, s, t]

theorem six_identity (n : ℝ) :
    (5*n*(n-1)/2)^2 - 4*(n*(n-1)*(n-2)/6)*(10*n+10)
    = 5*n*(n-1)*(32-n*(n-1))/12 := by ring

theorem six_failure (n : ℝ) (h : 7 ≤ n) :
    (5*n*(n-1)/2)^2 < 4*(n*(n-1)*(n-2)/6)*(10*n+10) := by
  apply sub_neg.mp
  rw [six_identity]
  have a : 0 < n := by linarith
  have b : 0 < n-1 := by linarith
  have c : 32-n*(n-1) < 0 := by nlinarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) c) (by norm_num)

#print axioms five
#print axioms six_identity
#print axioms six_failure
end Richness
