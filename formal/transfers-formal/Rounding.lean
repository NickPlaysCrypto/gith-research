import Mathlib

/- Adaptation of oeis-a228934, credited to @connoranderson.
   https://github.com/lefttosolve2/open-math-agents/tree/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6
   statements/oeis-a228934.lean and proofs/oeis-a228934.lean (Apache-2.0, see NOTICE).
   Standalone statement as a proposition, named theorem and isolated namespace. -/
namespace LTS.Rounding

/-!
# Signed optimal ascending continued fraction of √44 − 6

The expansion uses Artico's nearest-integer algorithm from A228929. Start at
the fractional part `√44 − 6`, and, with residual `z`, round `1/|z|` to get
the magnitude of the next digit. The digit has the sign of `z`.
The first residual supplies digit one, as in the published expansion.

Sources: https://oeis.org/A228934 and https://oeis.org/A228929
(OEIS Foundation, CC BY-SA 4.0).
Credit: @connoranderson
-/

namespace OMA.S_oeis_a228934

noncomputable def magnitude (z : ℝ) : ℤ := round (1 / |z|)

noncomputable def step (z : ℝ) : ℝ := |z| * magnitude z - 1

noncomputable def residual : ℕ → ℝ
  | 0 => Real.sqrt 44 - 6
  | n+1 => step (residual n)

noncomputable def digit (z : ℝ) : ℤ :=
  if z < 0 then -magnitude z else magnitude z

noncomputable def a (n : ℕ) : ℤ := digit (residual (n-1))

abbrev claim : Prop := (∀ n : ℕ, 4 ≤ n → a n < 0) ∧
    ∀ n : ℕ, 3 ≤ n →
      a (2*n) = 4*a (2*n-1)-4 ∧ a (2*n+1) = -2*(a (2*n-1))^2+1

end OMA.S_oeis_a228934


namespace OMA.S_oeis_a228934

def S (t : ℝ) (q : ℤ) := 0<t ∧ t<1/16 ∧ 2*q*t=1+t^2

lemma rounding_test (y : ℝ) (q : ℤ) (o : z = x ∨ z = -x) (w : x*q-1 = y) (p : 0 < x := by nlinarith)
    (_ : 2*y < x := by nlinarith) (_ : -2*y < x := by nlinarith) :
    step z = y ∧ (z = -x → digit z = -q) := by
  have r := (abs_eq p.le).2 o
  have : magnitude z = q := by
    rw [magnitude, round_eq_iff, r, Set.mem_Ico, le_div_iff₀ p, div_lt_iff₀ p]; constructor <;> linarith
  exact ⟨by rwa [step, this, r], by rintro rfl; simp [digit, p, this]⟩

lemma two_steps (h : S t q) (r : residual n = -(2*t-t^2)) :
    S (t^2) (2*q^2-1) ∧ residual (n+1+1) = -(2*t^2-(t^2)^2) ∧ a (n+1) = -q ∧ a (n+1+1) = -(4*(q+1)) ∧ 0 < q := by
  obtain ⟨p,l,e⟩ := h
  obtain ⟨f, g⟩ := rounding_test (-(t*(1-t)^2/2)) q (.inr r) (by linear_combination (1-t/2)*e)
  obtain ⟨i, j⟩ := rounding_test (-(2*t^2-(t^2)^2)) (4*(q+1)) (.inr f) (by push_cast; linear_combination (1-t)^2*e)
  exact ⟨⟨by positivity, by nlinarith, by push_cast; linear_combination (2*q*t+1+t^2)*e⟩, i, g r, j f,
    Int.cast_pos.1 (by nlinarith : (0:ℝ) < q)⟩

lemma initial : a 4 < 0 ∧ ∃ t q, S t q ∧ residual 4 = -(2*t-t^2) := by
  have h : √44^2 = 44 := by simp
  have : 6.6332495 < √44 := by rw [Real.lt_sqrt] <;> norm_num
  have : √44 < 6.633249581 := by nlinarith
  have b := (rounding_test (x := √44-6) (2*√44-13) 2 (.inl rfl) (by ring)).1
  have c := (rounding_test (8*√44-53) 4 (.inl b) (by ring)).1
  have e := (rounding_test (-(796-120*√44)) 15 (.inl c) (by ring)).1
  obtain ⟨f, g⟩ := rounding_test (-(2*(199-30*√44)-(199-30*√44)^2)) 99 (.inr e) (by linear_combination -900*h)
  exact ⟨(g e).trans_lt (by decide), _, 199, ⟨by linarith, by linarith, by linear_combination -900*h⟩, f⟩

lemma even_invariant (k) : ∃ t q, S t q ∧ residual (2*k+4) = -(2*t-t^2) :=
  k.rec initial.2 fun _ ⟨_,_,h,r⟩ => ⟨_, _, (two_steps h r).1, (two_steps h r).2.1⟩

end OMA.S_oeis_a228934

open OMA.S_oeis_a228934 in
theorem digitLaw : OMA.S_oeis_a228934.claim := by
  constructor <;> intro n hn
  · by_cases h : n = 4
    · exact h ▸ initial.1
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+4+1 ∨ n = 2*k+4+1+1 := ⟨(n-5)/2, by omega⟩ <;>
    obtain ⟨_,_,h,r⟩ := even_invariant k <;> have := two_steps h r <;> omega
  · obtain ⟨_,_,h,r⟩ := even_invariant (n-3)
    obtain ⟨h0,h3,h1,h2,-⟩ := two_steps h r
    rw [show 2*n = 2*(n-3)+4+1+1 by omega, Nat.add_sub_cancel, h1, h2, (two_steps h0 h3).2.2.1]
    ring_nf; simp

end LTS.Rounding
