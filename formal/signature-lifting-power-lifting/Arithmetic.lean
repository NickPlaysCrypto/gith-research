import Mathlib.Data.Nat.Choose.Lucas

/- Arithmetic part only. The group lifting criterion is proved on paper. -/
namespace Repetition

theorem choose_identity (L j : ℕ) (hL : 0 < L) (hj : 0 < j) :
    L * (L-1).choose (j-1) = L.choose j * j := by
  cases L with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ k => exact Nat.add_one_mul_choose_eq n k

theorem pascal_unit {p L b : ℕ} (hp : p.Prime) (hL : 0 < L)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ b → p ∣ L.choose j) :
    ∀ k : ℕ, k ≤ b → ¬ p ∣ (L-1).choose k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ k ih =>
    intro hk hd
    have hs := h (k+1) (by omega) hk
    have he : L.choose (k+1) = (L-1).choose k + (L-1).choose (k+1) := by
      cases L with
      | zero => omega
      | succ n => exact Nat.choose_succ_succ' n k
    rw [he] at hs
    exact ih (by omega) ((Nat.dvd_add_left hd).mp hs)

theorem prime_power_window {p a L b e : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hL : 0 < L)
    (lo : p^e ≤ b) (hi : b < p^(e+1)) :
    (∀ j : ℕ, 1 ≤ j → j ≤ b → p^a ∣ L.choose j) ↔ p^(a+e) ∣ L := by
  constructor
  · intro h
    have h1 : p ∣ p^a := by simpa using Nat.pow_dvd_pow p ha
    have hu := pascal_unit hp hL (b:=b) (fun j hpos hb => h1.trans (h j hpos hb))
    have hc := hp.coprime_iff_not_dvd.mpr (hu (p^e-1) (by omega))
    apply (hc.pow_left (a+e)).dvd_of_dvd_mul_right
    rw [choose_identity L (p^e) hL (Nat.pow_pos hp.pos), pow_add]
    exact Nat.mul_dvd_mul (h (p^e) (Nat.pow_pos hp.pos) lo) (dvd_refl _)
  · intro hd j hj hb
    have hj0 : j ≠ 0 := by omega
    have hl : j.factorization p ≤ e := by
      by_contra! hh
      have hh' := (hp.pow_dvd_iff_le_factorization hj0).mpr (show e+1 ≤ _ from hh)
      have := Nat.le_of_dvd hj hh'
      omega
    have H : p^(a+e) ∣ L.choose j * j := by
      rw [← choose_identity L j hL hj]
      exact hd.trans (Nat.dvd_mul_right _ _)
    by_cases hz : L.choose j = 0
    · rw [hz]
      exact dvd_zero _
    have hd' := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hz hj0)).mp H
    rw [Nat.factorization_mul hz hj0, Finsupp.add_apply] at hd'
    exact (hp.pow_dvd_iff_le_factorization hz).mpr (by omega)

theorem no_fixed_count {m L : ℕ} (hm : 1 < m) (hL : 0 < L) :
    ¬ ∀ j : ℕ, 1 ≤ j → j ≤ L → m ∣ L.choose j := by
  intro h
  have hh := h L hL (le_refl _)
  rw [Nat.choose_self] at hh
  have := Nat.le_of_dvd (by decide : 0 < 1) hh
  omega

theorem finite_window (m b : ℕ) (hm : 0 < m) :
    ∃ L : ℕ, 0 < L ∧ ∀ j : ℕ, 1 ≤ j → j ≤ b → m ∣ L.choose j := by
  let L := m * b.factorial
  have hL : 0 < L := Nat.mul_pos hm (Nat.factorial_pos b)
  refine ⟨L, hL, ?_⟩
  intro j hj hb
  apply Nat.dvd_of_mul_dvd_mul_right hj
  rw [← choose_identity L j hL hj]
  exact (Nat.mul_dvd_mul_left m (Nat.dvd_factorial hj hb)).trans (Nat.dvd_mul_right L _)

theorem quantifier_separation (m : ℕ) (hm : 1 < m) :
    (∀ b : ℕ, ∃ L : ℕ, 0 < L ∧ ∀ j : ℕ, 1 ≤ j → j ≤ b → m ∣ L.choose j) ∧
    ¬ ∃ L : ℕ, 0 < L ∧ ∀ b j : ℕ, 1 ≤ j → j ≤ b → m ∣ L.choose j := by
  constructor
  · intro b
    exact finite_window m b (by omega)
  · rintro ⟨L, hL, hall⟩
    exact no_fixed_count hm hL (hall L)

end Repetition
