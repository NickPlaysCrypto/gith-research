import Mathlib.Data.Nat.BitIndices
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace FermatHunt

theorem no_cubic_form (n a b : ℕ) :
    (2^n)^2 + 1 ≠ a^2 + 27*b^2 := by
  have h : 2^n % 3 ≠ 0 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    omega
  intro he
  have hm := congrArg (fun t : ℕ => t % 3) he
  change ((2^n)^2 + 1) % 3 = (a^2 + 27*b^2) % 3 at hm
  rw [Nat.add_mod, Nat.add_mod (a^2), Nat.pow_mod (2^n) 2, Nat.pow_mod a 2] at hm
  have h₁ : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by omega
  have h₂ : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> rw [h₁,h₂] at hm <;> omega

theorem second_factor {s x y : ℕ} (hn : x^2+y^2=s^2+1)
    (hx : 1 < x) (hy : 1 < y) :
    1 < Nat.gcd (s^2+1) (x+s*y) ∧ Nat.gcd (s^2+1) (x+s*y) < s^2+1 := by
  have hxs : x < s := by nlinarith
  have hys : y < s := by nlinarith
  have hp : x < s*y := by nlinarith
  have hq : x+s*y < s^2+1 := by nlinarith [Nat.mul_le_mul_left s hys]
  have hd : s^2+1 ∣ (x+s*y)*(s*y-x) := by
    refine ⟨y^2-1, ?_⟩
    have he : s*y-x+x=s*y := Nat.sub_add_cancel hp.le
    have he' : y^2-1+1=y^2 := Nat.sub_add_cancel (by nlinarith)
    nlinarith [congrArg (fun z => (x+s*y)*z) he,
      congrArg (fun z => (s^2+1)*z) he']
  constructor
  · have hpos := Nat.gcd_pos_of_pos_left (x+s*y) (show 0 < s^2+1 by omega)
    by_contra bad
    have hc : Nat.Coprime (s^2+1) (x+s*y) := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    have := Nat.le_of_dvd (by omega : 0 < s*y-x) (hc.dvd_of_dvd_mul_left hd)
    omega
  · exact lt_of_le_of_lt (Nat.gcd_le_right _ (by omega)) hq

theorem ray_gap {s x y a b h t : ℤ} (hn : x^2+y^2=s^2+1)
    (hr : a^2+b^2=h^2) (ht : a*x+b*y=h*s-t) :
    (a*y-b*x)^2 = h^2+2*h*s*t-t^2 := by
  have eq : (a*y-b*x)^2+(a*x+b*y)^2 = (a^2+b^2)*(x^2+y^2) := by ring
  rw [hn, hr, ht] at eq
  nlinarith

theorem weight_succ (n : ℕ) : (n+1).bitIndices.length ≤ n.bitIndices.length+1 := by
  induction n using Nat.binaryRec with
  | zero => decide
  | bit b n ih =>
    cases b
    · simp
    · rw [Nat.bit_true, show 2*n+1+1=2*(n+1) by omega]
      simp only [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one,
        List.length_cons,List.length_map]
      omega

theorem weight_add_pow (z j : ℕ) :
    (z+2^j).bitIndices.length ≤ z.bitIndices.length+1 := by
  induction j generalizing z with
  | zero => exact weight_succ z
  | succ j ih =>
    rcases Nat.even_or_odd z with ⟨a,ha⟩|⟨a,ha⟩
    · rw [ha, ← two_mul, pow_succ', ← mul_add]
      simpa only [Nat.bitIndices_two_mul, List.length_map] using ih a
    · rw [ha, pow_succ', show 2*a+1+2*2^j=2*(a+2^j)+1 by ring]
      simp only [Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      have := ih a
      omega

def bitsValue (l : List ℕ) : ℕ := (l.map (fun i => 2^i)).sum

theorem weight_shifted_sum (l : List ℕ) (z j : ℕ) :
    (z+2^j*bitsValue l).bitIndices.length ≤ z.bitIndices.length+l.length := by
  induction l generalizing z with
  | nil => simp [bitsValue]
  | cons a l ih =>
    rw [show bitsValue (a::l) = 2^a+bitsValue l by simp [bitsValue],
        mul_add, ← pow_add, ← add_assoc, List.length_cons]
    have := ih (z+2^(j+a))
    have := weight_add_pow z (j+a)
    omega

theorem weight_square_sum (l : List ℕ) (z : ℕ) :
    2*(z+(bitsValue l)^2).bitIndices.length ≤
    2*z.bitIndices.length+l.length*(l.length+1) := by
  induction l generalizing z with
  | nil => simp [bitsValue]
  | cons a l ih =>
    rw [show bitsValue (a::l) = 2^a+bitsValue l by simp [bitsValue],
        show z+(2^a+bitsValue l)^2 =
          (z+2^(a+a)+2^(a+1)*bitsValue l)+(bitsValue l)^2 by
            rw [pow_add, pow_succ]; ring, List.length_cons]
    have h₁ := ih (z + 2^(a+a) + 2^(a+1)*bitsValue l)
    have h₂ := weight_shifted_sum l (z+2^(a+a)) (a+1)
    have h₃ := weight_add_pow z (a+a)
    nlinarith

theorem weight_ones (m : ℕ) : (2^m-1).bitIndices.length=m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 0 < 2^m := by positivity
    rw [pow_succ, show 2^m*2-1 = 2*(2^m-1)+1 by omega]
    simp [ih]

theorem weight_square (n z : ℕ) :
    2*(z+n^2).bitIndices.length ≤
      2*z.bitIndices.length+n.bitIndices.length*(n.bitIndices.length+1) := by
  simpa only [bitsValue, Nat.sum_map_two_pow_bitIndices] using
    weight_square_sum n.bitIndices z

theorem weight_diff {j m z : ℕ} (hj : j ≤ m) (hz : z+2^j=(2^m)^2) :
    m ≤ z.bitIndices.length := by
  have he : z = 2^j*(2^(m+m-j)-1) := by
    have eq : 2^j*2^(m+m-j) = (2^m)^2 := by
      rw [← pow_add, show j+(m+m-j) = m+m by omega, pow_add, sq]
    rw [Nat.mul_sub, eq, mul_one]
    omega
  rw [he, Nat.bitIndices_two_pow_mul, List.length_map, weight_ones]
  omega

theorem sparse_bound {m x y : ℕ} (hn : x^2+y^2=(2^m)^2+1)
    (ho : Odd x) (hx : 1 < x) (hy : 1 < y) :
    2*m+4 ≤ x.bitIndices.length*(x.bitIndices.length+1) +
      y.bitIndices.length*(y.bitIndices.length+1) := by
  obtain ⟨u,rfl⟩ := ho
  cases hu : u.bitIndices with
  | nil =>
    have hh := Nat.sum_map_two_pow_bitIndices u
    rw [hu] at hh
    simp at hh
    omega
  | cons j l =>
    have hrep : u = 2^j + bitsValue l := by
      have h := Nat.sum_map_two_pow_bitIndices u
      rw [hu] at h
      simpa [bitsValue] using h.symm
    have hu' : 2*u+1 < 2^m := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left h 2]
    have hj : j+2 ≤ m := by
      have : 2^(j+1) < 2^m := by rw [pow_succ]; omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    let z := y^2+(2*u)^2
    have hz : z+2^2*bitsValue l + 2^(j+2) = (2^m)^2 := by
      dsimp [z]
      rw [pow_add]
      nlinarith
    have h₁ := weight_diff hj hz
    have h₂ := weight_shifted_sum l z 2
    have h₃ := weight_square (2*u) (y^2)
    have h₄ := weight_square y 0
    simp only [Nat.bitIndices_zero, List.length_nil, zero_add, mul_zero,
      Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one, hu, List.length_map,
      List.length_cons] at h₃ h₄ ⊢
    dsimp [z] at h₁ h₂
    nlinarith

theorem sparse_total {m x y : ℕ} (hn : x^2+y^2=(2^m)^2+1)
    (ho : Odd x) (hx : 1 < x) (hy : 1 < y) :
    let w := x.bitIndices.length+y.bitIndices.length
    2*m+2+w ≤ w*w := by
  have positive : ∀ n : ℕ, 1 < n → 1 ≤ n.bitIndices.length := by
    intro n h
    have hr := Nat.sum_map_two_pow_bitIndices n
    cases hh : n.bitIndices with
    | nil => simp [hh] at hr; omega
    | cons i l => simp
  have hx' := positive x hx
  have hy' := positive y hy
  have ht := sparse_bound hn ho hx hy
  dsimp
  nlinarith [Nat.mul_le_mul hx' hy']

theorem sparse_f33 {m x y : ℕ} (hm : m = 4294967296)
    (hn : x^2+y^2=(2^m)^2+1) (ho : Odd x) (hx : 1 < x) (hy : 1 < y) :
    92683 ≤ x.bitIndices.length+y.bitIndices.length := by
  have ht := sparse_total hn ho hx hy
  dsimp at ht
  generalize x.bitIndices.length+y.bitIndices.length = w at ht ⊢
  by_contra bad
  have hw : w ≤ 92682 := by omega
  nlinarith [Nat.mul_le_mul hw hw]

theorem small_multiple {z s : ℤ} (hd : s ∣ z) (hl : -s < z) (hu : z < s) :
    z = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

/-- A common denominator admitting two very small rounding errors
    must share a nontrivial factor with the norm. -/
theorem common_denominator {s x y a b d u v : ℤ}
    (hn : x^2+y^2=s^2+1) (hs : 0 < s) (hx : 1 < x) (hy : 1 < y)
    (hd : 0 < d) (hb : 3*d^2 < s)
    (ha : a^2 ≤ d^2) (hc : b^2 ≤ d^2)
    (hu : d*x = a*s+u) (hv : d*y = b*s+v) (herr : u^2+v^2 < s) :
    ¬ IsCoprime (s^2+1) d := by
  intro cop
  have eq : s*((d^2-a^2-b^2)*s-2*(a*u+b*v)) = u^2+v^2-d^2 := by
    linear_combination -(d^2)*hn + (d*x+a*s+u)*hu + (d*y+b*s+v)*hv
  have he : u^2+v^2-d^2 = 0 :=
    small_multiple ⟨_,eq.symm⟩ (by nlinarith [sq_nonneg u,sq_nonneg v])
      (by nlinarith [sq_nonneg d])
  rw [he] at eq
  have eq' := (mul_eq_zero.mp eq).resolve_left (ne_of_gt hs)
  have ht : 2*(a*u+b*v) = 0 :=
    small_multiple (s := s) ⟨d^2-a^2-b^2, by nlinarith⟩
      (by nlinarith [sq_nonneg (a+u), sq_nonneg (b+v)])
      (by nlinarith [sq_nonneg (a-u), sq_nonneg (b-v)])
  have dot : u*x+v*y = d := by
    apply mul_left_cancel₀ (ne_of_gt hd)
    have hzero : a*u+b*v=0 := by omega
    linear_combination u*hu + v*hv + s*hzero + he
  have cross : (u*y-v*x)^2 = (d*s)^2 := by
    linear_combination (u^2+v^2)*hn + (s^2+1)*he - (u*x+v*y+d)*dot
  have hxs : x < s := by nlinarith
  have hys : y < s := by nlinarith
  have hi : x+s*y < s^2+1 := by nlinarith [mul_le_mul_of_nonneg_left hys.le hs.le]
  have lo : x < s*y := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp cross with h|h
  · have dv : s^2+1 ∣ x+s*y := by
      apply cop.dvd_of_dvd_mul_left
      refine ⟨u, ?_⟩
      linear_combination -x*dot - y*h + u*hn
    have := small_multiple dv (by nlinarith) hi
    omega
  · have dv : s^2+1 ∣ s*y-x := by
      apply cop.dvd_of_dvd_mul_left
      refine ⟨-u, ?_⟩
      linear_combination x*dot + y*h - u*hn
    have := small_multiple dv (by nlinarith) (by nlinarith)
    omega

end FermatHunt
