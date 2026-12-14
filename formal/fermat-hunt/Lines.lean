import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatHunt

theorem gaussian_line (c j z : ℤ) :
    (1+c^2)*((j+c*z)^2+z^2) = j^2+(c*j+(1+c^2)*z)^2 := by ring

theorem line_strike {p : ℕ} (c j z h t i : ZMod p) (hi : i^2 = -1) :
    (j+(c+i)*(z+h*t))*(j+(c-i)*(z+h*t)) =
      (j+c*(z+h*t))^2+(z+h*t)^2 := by
  calc
    _ = (j+c*(z+h*t))^2-i^2*(z+h*t)^2 := by ring
    _ = _ := by rw [hi]; ring

-- Once the initial residue is right, translating z by H preserves it.
theorem line_shift (c j z h t w : ℤ) (hw : c*j+(1+c^2)*z=h*w) :
    h^2 ∣ ((j+c*(z+h*t))^2+(z+h*t)^2)-((j+c*z)^2+z^2) := by
  refine ⟨2*w*t+(1+c^2)*t^2, ?_⟩
  calc
    _ = 2*h*t*(c*j+(1+c^2)*z)+h^2*(1+c^2)*t^2 := by ring
    _ = _ := by rw [hw]; ring

-- With a half-step offset in the projection, t and t^2 agree modulo two.
theorem half_shift (c j z h t w : ℤ) (hc : Even c)
    (hw : 2*(c*j+(1+c^2)*z)=h*(2*w+1)) :
    2*h^2 ∣ ((j+c*(z+h*t))^2+(z+h*t)^2)-((j+c*z)^2+z^2) := by
  obtain ⟨b,hb⟩ := Int.two_dvd_mul_add_one t
  obtain ⟨a,ha⟩ := hc
  refine ⟨w*t+b+2*a^2*t^2, ?_⟩
  calc
    _ = h*t*(2*(c*j+(1+c^2)*z))+h^2*(1+c^2)*t^2 := by ring
    _ = h^2*(2*w*t+t*(t+1)+c^2*t^2) := by rw [hw]; ring
    _ = _ := by rw [hb,ha]; ring

-- The order sign condition forces the full power of two at every prime factor.
theorem order_multiple {p k n : ℕ} [Fact p.Prime]
    (hne : (-1 : ZMod p) ≠ 1) (ha : (2 : ZMod p) ≠ 0)
    (h : (2 : ZMod p)^(k*2^n) = -1) :
    2^(n+1) ∣ p-1 := by
  let r := orderOf (2 : ZMod p)
  have hd : r ∣ 2*(k*2^n) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h]
    ring
  have hn : ¬ r ∣ k*2^n := by
    intro hr
    exact hne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hr))
  obtain ⟨b,hb⟩ := hd
  have hbodd : Odd b := by
    rcases Nat.even_or_odd b with ⟨d,hd'⟩|odd
    · exact (hn ⟨d, by rw [hd',mul_add] at hb; omega⟩).elim
    · exact odd
  have dv : 2^(n+1) ∣ r*b := ⟨k, by rw [← hb,pow_succ]; ring⟩
  have dv' := ((Nat.coprime_two_left.mpr hbodd).pow_left (n+1)).dvd_of_dvd_mul_right dv
  exact dvd_trans dv' (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha))

-- For q below B^3 the sum of the two coefficients fits in one base-B digit.
theorem split_digits {B a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hp : q=(1+B*a)*(1+B*b)) (hlt : q < B^3) :
    ((q-1)/B)%B = a+b ∧ ((q-1)/B)/B = a*b := by
  have hs : a+b < B := by
    by_contra! hh
    have hprod : a+b ≤ a*b+1 := by nlinarith
    have ht : B*B ≤ (a+b)+B*(a*b) := by
      nlinarith [Nat.mul_le_mul_left B (show B ≤ a*b+1 by omega)]
    nlinarith [Nat.mul_le_mul_left B ht]
  have hv : q-1 = B*((a+b)+B*(a*b)) := by
    rw [hp,show (1+B*a)*(1+B*b)=B*((a+b)+B*(a*b))+1 by ring]
    omega
  rw [hv,Nat.mul_div_cancel_left _ hB,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hs,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hs,zero_add]
  exact ⟨rfl,rfl⟩

theorem split_discriminant (a b : ℤ) :
    (a+b)^2-4*(a*b)=(a-b)^2 := by ring

theorem inherited_residue {q B : ℕ} (hp : ∀ p : ℕ, p.Prime → p ∣ q → B ∣ p-1)
    (d : ℕ) (hd : 0 < d) (hdq : d ∣ q) : ∃ a : ℕ, d=1+B*a := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨0,by simp⟩
  | prime p h =>
    obtain ⟨a,ha⟩ := hp p h hdq
    have := h.one_lt
    exact ⟨a,by omega⟩
  | mul u v hu hv =>
    obtain ⟨a,ha⟩ := hu (Nat.pos_of_mul_pos_right hd)
      (dvd_trans (dvd_mul_right u v) hdq)
    obtain ⟨b,hb⟩ := hv (Nat.pos_of_mul_pos_left hd)
      (dvd_trans (dvd_mul_left v u) hdq)
    exact ⟨a+b+B*a*b, by rw [ha,hb]; ring⟩

theorem prime_of_no_split {q B : ℕ} (hq : 2 ≤ q) (hB : 0 < B) (hlt : q < B^3)
    (hp : ∀ p : ℕ, p.Prime → p ∣ q → B ∣ p-1)
    (reject : ∀ a b : ℕ, 0 < a → 0 < b → ((q-1)/B)%B = a+b →
      ((q-1)/B)/B = a*b → False) : q.Prime := by
  by_contra hn
  obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq hq).mp hn
  have hup : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  have hvp : 0 < v := Nat.pos_of_mul_pos_left (by omega : 0 < u*v)
  obtain ⟨a,ha⟩ := inherited_residue hp u hup ⟨v,he.symm⟩
  obtain ⟨b,hb⟩ := inherited_residue hp v hvp ⟨u,by rw [mul_comm,he]⟩
  have ha' : 0 < a := by
    by_contra! h
    rw [show a=0 by omega,mul_zero,add_zero] at ha
    rw [ha,one_mul] at he
    omega
  have hb' : 0 < b := by
    by_contra! h
    rw [show b=0 by omega,mul_zero,add_zero] at hb
    rw [hb,mul_one] at he
    omega
  rw [ha,hb] at he
  exact (split_digits ha' hb' hB he.symm hlt).elim (reject a b ha' hb')

theorem odd_projection {q : ℕ} {x : ZMod q} (h : x = -1) {d : ℕ} (hd : Odd d) :
    x^d = -1 := by rw [h,hd.neg_one_pow]

end FermatHunt
