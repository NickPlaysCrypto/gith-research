import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A gap in the valuations of proper divisors of classical Fermat numbers. -/
namespace FermatDescent

set_option maxHeartbeats 800000

/-- Descent on an asymmetric integral conic. -/
theorem jump {t k x y : ℕ} (ht : 0 < t) (hk : 0 < k)
    (ho : t = 1 ∨ (t % 2 = 0 ∧ x % 2 = 1)) (hc : x.Coprime y)
    (he : x^2 + t*y^2 = k*(t*x*y + 1)) :
    k = 1 ∧ (t = 1 ∨ t-2 ∣ y ∨ x ≡ y [MOD t-2]) := by
  by_cases hx : x = 0
  · subst x
    have ht1 : t = 1 := by omega
    have hy : y = 1 := by simpa using hc
    subst y
    subst t
    exact ⟨by simpa [eq_comm] using he, Or.inl rfl⟩
  by_cases hy : y = 0
  · subst y
    have hx1 : x = 1 := by simpa using hc
    subst x
    exact ⟨by simpa [eq_comm] using he, Or.inr (Or.inl (dvd_zero _))⟩
  have xp : 1 ≤ x := by omega
  have yp : 1 ≤ y := by omega
  have hkt : k ≤ k*t := by simpa using Nat.mul_le_mul_left k (show 1 ≤ t from ht)
  have xle : x ≤ k*t*y := by
    by_contra! hn
    have hkx : k < x := lt_of_le_of_lt (le_trans hkt (Nat.le_mul_of_pos_right _ yp)) hn
    nlinarith only [he, hkx, Nat.mul_le_mul_right x hn, Nat.zero_le (t*y^2)]
  have yle : y ≤ k*x := by
    by_contra! hn
    have hky : k < y := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ xp) hn
    have hty : k < t*y := lt_of_lt_of_le hky (Nat.le_mul_of_pos_left _ ht)
    nlinarith only [he, hty, Nat.mul_le_mul_right (t*y) hn, Nat.zero_le (x^2)]
  by_cases dx : k*t*y < 2*x
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le xle
    have hu' : u^2 + t*y^2 = k*(t*u*y+1) := by
      nlinarith only [he, congrArg (· * x) hu, congrArg (· * u) hu]
    have co : u.Coprime y := by
      apply Nat.coprime_of_dvd
      intro p hp hpu hpy
      have hpx : p ∣ x := (Nat.dvd_add_iff_left hpu).mpr (hu ▸ dvd_mul_of_dvd_right hpy (k*t))
      exact hp.not_dvd_one (Nat.dvd_gcd hpx hpy |>.trans (by rw [show Nat.gcd x y = 1 from hc]))
    have ou : t = 1 ∨ (t % 2 = 0 ∧ u % 2 = 1) := by
      have l : k*t*y = t*(k*y) := by ring
      have m := Nat.mul_mod t (k*y) 2
      rcases ho with h|⟨h,h'⟩
      · exact Or.inl h
      · rw [h,zero_mul] at m
        omega
    obtain ⟨hk1, hw⟩ := jump ht hk ou co hu'
    refine ⟨hk1, ?_⟩
    rcases hw with ht1 | h | h
    · exact Or.inl ht1
    · exact Or.inr (Or.inl h)
    · by_cases h1 : t = 1
      · exact Or.inl h1
      right; right
      have tel : 2 ≤ t := by omega
      have hh : x+u ≡ y+y [MOD t-2] := by
        rw [← hu, hk1, one_mul, ← two_mul]
        exact ((Nat.modEq_iff_dvd' tel).mpr (dvd_refl _)).symm.mul_right y
      exact h.add_right_cancel hh
  · have dy : k*x < 2*y := by
      by_contra! h
      have dx : 2*x ≤ k*t*y := by omega
      nlinarith only [he, hk, Nat.mul_le_mul_right x dx, Nat.mul_le_mul_right (t*y) h]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le yle
    have hv' : x^2 + t*v^2 = k*(t*x*v+1) := by
      nlinarith only [he, congrArg (· * (t*y)) hv, congrArg (· * (t*v)) hv]
    have co : x.Coprime v := by
      apply Nat.coprime_of_dvd
      intro p hp hpx hpv
      have hpy : p ∣ y := (Nat.dvd_add_iff_left hpv).mpr (hv ▸ dvd_mul_of_dvd_right hpx k)
      exact hp.not_dvd_one (Nat.dvd_gcd hpx hpy |>.trans (by rw [hc]))
    obtain ⟨hk1, hw⟩ := jump ht hk ho co hv'
    rw [hk1,one_mul] at hv
    refine ⟨hk1, ?_⟩
    rcases hw with ht1 | h | h
    · exact Or.inl ht1
    · right; right
      rw [hv]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right y v)).mpr (by simpa using h) |>.symm
    · right; left
      rw [hv] at h
      exact (Nat.modEq_iff_dvd' (Nat.le_add_left v y)).mp h.symm |>.trans (by simp)
termination_by x+y
decreasing_by all_goals omega

/-- The initial size bound and the carry k. Here the cofactor need not be prime. -/
theorem carry {L s x : ℕ} (hx : 0 < x)
    (hl : 2^s*x + 1 < 2^L + 1) (hd : 2^s*x + 1 ∣ 2^L + 1) :
    3*s ≤ L ∧ ∃ k : ℕ, 0 < k ∧ x^2 + 2^(L-2*s) = k*(2^s*x + 1) := by
  let m := 2^s
  have hm : 0 < m := pow_pos (by decide) _
  have hs : s ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (le_trans (Nat.le_mul_of_pos_right _ hx) (by omega))
  obtain ⟨b,hb⟩ := hd
  change 2^L + 1 = (m*x+1)*b at hb
  have hb1 : 1 < b := by
    change m*x+1 < 2^L+1 at hl
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left (m*x+1) h, hl, hb]
  have hbd : m ∣ b-1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right m (x*b))).mpr
    have he : b-1 + m*(x*b) = 2^L := by
      have hh : 2^L+1 = b + m*(x*b) := by rw [hb]; ring
      omega
    rw [he]
    exact Nat.pow_dvd_pow _ hs
  obtain ⟨c,hc⟩ := hbd
  have hcp : 0 < c := by
    by_contra! h
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  have hb' : b = m*c+1 := by omega
  rw [hb'] at hb
  have hsize : m^2 ≤ 2^L := by
    have ha : m+1 ≤ m*x+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right m hx) _
    have hd : m+1 ≤ m*c+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right m hcp) _
    nlinarith only [Nat.mul_le_mul ha hd, hb, hm]
  have hs2 : 2*s ≤ L := by
    rw [show m^2 = 2^(2*s) by unfold m; rw [mul_comm 2 s,pow_mul]] at hsize
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hsize
  let f := 2^(L-2*s)
  have hsplit : 2^L = m^2*f := by
    unfold f m
    rw [← pow_mul, ← pow_add, mul_comm s 2, Nat.add_sub_of_le hs2]
  have hbal : m*f = m*(x*c)+(x+c) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [hsplit] at hb
    nlinarith only [hb]
  have ha : m ∣ x+c :=
    (Nat.dvd_add_iff_right (dvd_mul_right m (x*c))).mpr (by rw [← hbal]; exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := ha
  have hkp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hf : f = x*c+k := by
    rw [hk, ← mul_add] at hbal
    exact Nat.eq_of_mul_eq_mul_left hm hbal
  have hmle : m ≤ f := by
    have := Nat.le_mul_of_pos_right m hkp
    have low : x+c ≤ x*c+1 := by nlinarith
    omega
  have hs3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hmle
  refine ⟨by omega,k,hkp,?_⟩
  change x^2+f = k*(m*x+1)
  nlinarith only [hf,congrArg (· * x) hk]


/-- For L a multiple of four but not of three, 2^L+1 has no nontrivial
    proper divisor equal to 1 modulo 2^(L/4). -/
theorem quarter_exact {L s x : ℕ} (h4 : 4 ∣ L) (h3 : ¬ 3 ∣ L)
    (hodd : Odd x) (hl : 2^s*x+1 < 2^L+1) (hd : 2^s*x+1 ∣ 2^L+1) :
    4*s < L := by
  have hxo := Nat.odd_iff.mp hodd
  obtain ⟨hs,k,hk,hEq⟩ := carry (by omega : 0 < x) hl hd
  by_contra! hw
  let r := L-3*s
  let d := 4*s-L
  have hr : 1 ≤ r := by
    have : L ≠ 3*s := fun hh => h3 ⟨s,hh⟩
    unfold r
    omega
  have he : d+r=s := by unfold d r; omega
  have hcase : d=0 ∨ 4 ≤ d := by
    obtain ⟨j,hj⟩ := h4
    unfold d
    omega
  have hy : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have y2 : 2 ∣ 2^r := dvd_pow_self 2 (by omega : r ≠ 0)
  have hp : 2^d * 2^r = 2^s := by rw [← pow_add,he]
  have hlift : x^2+2^d*(2^r)^2 = k*(2^d*x*2^r+1) := by
    rw [show 2^d*x*2^r = 2^s*x by rw [← hp]; ring,
        show 2^d*(2^r)^2 = 2^(L-2*s) by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact hEq
  have ho : 2^d=1 ∨ (2^d%2=0 ∧ x%2=1) := by
    rcases hcase with h|h
    · left; rw [h,pow_zero]
    · exact Or.inr ⟨Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega)),hxo⟩
  obtain ⟨hk1,hrule⟩ := jump (pow_pos (by decide : 0 < 2) d) hk ho
    ((Nat.coprime_two_right.mpr hodd).pow_right r) hlift
  by_cases hz : d=0
  · rw [hz,pow_zero,hk1] at hlift
    nlinarith only [hlift,sq_nonneg ((x:ℤ)*2-↑(2^r:ℕ)),hy,
      Nat.mul_le_mul hy hy]
  have hd4 : 4 ≤ d := by omega
  have h16 : 16 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd4
  have hmod : 4 ∣ 2^d := by
    exact Nat.pow_dvd_pow 2 (show 2 ≤ d by omega)
  have heven : 2 ∣ 2^d-2 := by omega
  rcases hrule with h|h|h
  · omega
  · obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    have hj2 : 2 ≤ j := by
      by_contra! hj'
      interval_cases j <;> norm_num at hj <;> omega
    have hh : 4 ∣ 2^j := Nat.pow_dvd_pow 2 hj2
    omega
  · have hm : x%2 = (2^r)%2 := h.of_dvd heven
    omega


theorem quarter {n q : ℕ} (hn : 2 ≤ n) (hlo : 1 < q)
    (hlt : q < Nat.fermatNumber n) (hd : q ∣ Nat.fermatNumber n) :
    ¬ 2^(2^(n-2)) ∣ q-1 := by
  obtain ⟨s,x,hx,hq⟩ := Nat.exists_eq_two_pow_mul_odd (show q-1 ≠ 0 by omega)
  have eq : q = 2^s*x+1 := by omega
  have h4 : 4 ∣ 2^n := Nat.pow_dvd_pow 2 hn
  have h3 : ¬3 ∣ 2^n := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hh := quarter_exact h4 h3 hx (eq ▸ hlt) (eq ▸ hd)
  intro h
  rw [hq] at h
  have hs : 2^(n-2) ≤ s :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_right.mpr hx).symm.pow_left _).dvd_of_dvd_mul_right h)
  have he : 4 * 2^(n-2) = 2^n := by
    change 2^2 * 2^(n-2) = 2^n
    rw [← pow_add,Nat.add_sub_of_le hn]
  omega



/-- The window for a proper prime factor, including both endpoints explicitly. -/
theorem window {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hlt : p < Nat.fermatNumber n) (hd : p ∣ Nat.fermatNumber n) :
    ∃ s x : ℕ, Odd x ∧ p = 2^s*x + 1 ∧ n+2 ≤ s ∧ s < 2^(n-2) := by
  obtain ⟨s,x,hx,hq⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1 ≠ 0 by have := hp.two_le; omega)
  have eq : p = 2^s*x+1 := by have := hp.two_le; omega
  have hi := quarter hn hp.one_lt hlt hd
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt n p hn hp hd
  have dv : 2^(n+2) ∣ 2^s*x := by
    rw [← hq,hk,Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hlo : n+2 ≤ s := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_right.mpr hx).symm.pow_left _).dvd_of_dvd_mul_right dv)
  refine ⟨s,x,hx,eq,hlo,?_⟩
  by_contra! h
  apply hi
  rw [hq]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _

/-- The two bounds suffice for the entire initial block. -/
theorem initial {n : ℕ} (hn : n ≤ 4) : (Nat.fermatNumber n).Prime := by
  by_cases h : 2 ≤ n
  · have lim : 2^(n-2) ≤ n+2 := by interval_cases n <;> decide
    have hp := Nat.minFac_prime (Nat.fermatNumber_ne_one n)
    have hd := Nat.minFac_dvd (Nat.fermatNumber n)
    have le := Nat.le_of_dvd (lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber n)) hd
    rcases le.eq_or_lt with he|hlt
    · rwa [he] at hp
    · obtain ⟨_,_,_,_,_,_⟩ := window h hp hlt hd
      omega
  · interval_cases n <;> simp [Nat.prime_three, Nat.prime_five]

theorem fifth {p : ℕ} (hp : p.Prime) (hlt : p < Nat.fermatNumber 5)
    (hd : p ∣ Nat.fermatNumber 5) : ∃ x, Odd x ∧ p = 128*x+1 := by
  obtain ⟨s,x,hx,eq,lo,hi⟩ := window (by decide : 2 ≤ 5) hp hlt hd
  have : s = 7 := by norm_num at lo hi; omega
  subst s
  exact ⟨x,hx,eq⟩

/-- No prime divisor of a composite F_n can divide a^(2^j)+1 this late. -/
theorem late_coprime {n j : ℕ} (hn : 2 ≤ n) (hj : 2^(n-2) ≤ j+1)
    (hc : ¬ (Nat.fermatNumber n).Prime) (a : ℕ) :
    (Nat.fermatNumber n).Coprime (a^(2^j)+1) := by
  apply Nat.coprime_of_dvd
  intro p hp hd ha
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.odd_fermatNumber n).not_two_dvd_nat hd
  have le := Nat.le_of_dvd (lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber n)) hd
  have lt : p < Nat.fermatNumber n := le.lt_of_ne (by
    intro h; exact hc (h ▸ hp))
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 ha
  apply quarter hn hp.one_lt lt hd
  rw [hk, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hj) _

/-- Once above the cutoff, extra squarings can never create a 1 on a composite. -/
theorem collapse {n j w : ℕ} (hn : 2 ≤ n) (hj : 2^(n-2) ≤ j+1)
    (hc : ¬ (Nat.fermatNumber n).Prime) (a : ℕ) (ha : 0 < a) :
    Nat.fermatNumber n ∣ a^(2^(j+w))-1 ↔ Nat.fermatNumber n ∣ a^(2^j)-1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.add_succ, pow_succ (2 : ℕ), pow_mul]
    have hu : 1 ≤ a^(2^(j+w)) := Nat.one_le_pow _ _ ha
    have sqm : (a^(2^(j+w)))^2 - 1 = (a^(2^(j+w))+1)*(a^(2^(j+w))-1) := by
      rw [Nat.mul_sub, mul_one, sq]
      have h : a^(2^(j+w)) * a^(2^(j+w)) ≥ 1 := Nat.one_le_pow _ _ ha |>.trans
        (Nat.le_mul_of_pos_right _ hu)
      rw [add_mul,one_mul]
      omega
    rw [sqm]
    exact Iff.trans ⟨(late_coprime hn (show 2^(n-2) ≤ j+w+1 by omega) hc a).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩ ih


/-- In the prime case there is a root at every depth j < L. -/
theorem prime_root {p L j : ℕ} (hp : p.Prime) (hpL : p-1 = 2^L) (hj : j < L) :
    ∃ a : ℕ, p ∣ a^(2^j)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units,hpL] at hg
  let b : ZMod p := (g : ZMod p)
  have hb : orderOf b = 2^L := by
    unfold b
    rw [orderOf_units,hg]
  let z := b^(2^(L-1))
  have hfull := pow_orderOf_eq_one b
  have hL : 2^L = 2^(L-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  rw [hb,hL,pow_mul] at hfull
  have hne : z ≠ 1 := by
    intro h
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show L-1 < L by omega)
    have hd : orderOf b ∣ 2^(L-1) := orderOf_dvd_of_pow_eq_one h
    rw [hb] at hd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by positivity) hd)
  have hz : z = -1 := (sq_eq_one_iff.mp hfull).resolve_left hne
  let w := b^(2^(L-1-j))
  refine ⟨w.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    ZMod.natCast_zmod_val, ← eq_neg_iff_add_eq_zero]
  unfold w
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (show j ≤ L-1 by omega)]
  exact hz

/-- A single local root even at just the quarter cutoff already implies primality. -/
theorem root_criterion {n j : ℕ} (hn : 2 ≤ n) (hj : 2^(n-2) ≤ j+1)
    (hL : j < 2^n) :
    (Nat.fermatNumber n).Prime ↔
      ∃ a : ℕ, ¬ (Nat.fermatNumber n).Coprime (a^(2^j)+1) := by
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := prime_root hp (by simp [Nat.fermatNumber]) hL
    exact ⟨a,fun hc => Nat.fermatNumber_ne_one n (hc.eq_one_of_dvd ha)⟩
  · rintro ⟨a,ha⟩
    by_contra hc
    exact ha (late_coprime hn hj hc a)

end FermatDescent


namespace FermatDescent

/-- The explicit common root tower reaches level n+1 for every n >= 2. -/
theorem guaranteed {n : ℕ} (hn : 2 ≤ n) :
    Nat.fermatNumber n ∣ (2^(2^(n-1))-1)^(2^(n+1)) + 1 := by
  let N := Nat.fermatNumber n
  let u : ZMod N := 2^(2^(n-1))
  have h0 : (2:ZMod N)^(2^n) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have hd : N ∣ 2^(2^n)+1 := dvd_refl _
    simpa using (ZMod.natCast_eq_zero_iff (2^(2^n)+1) N).mpr hd
  have hu : u^2 = -1 := by
    unfold u
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact h0
  have h4 : (-u)^4 = 1 := by
    rw [show 4=2*2 by decide, pow_mul, neg_sq, hu, neg_one_sq]
  have hh : (-u)^(2^n) = 1 := by
    obtain ⟨d,hd⟩ := (show 4 ∣ 2^n from Nat.pow_dvd_pow 2 hn)
    rw [hd,pow_mul,h4,one_pow]
  have hi : (u-1)^2 = 2*(-u) := by
    linear_combination hu
  change N ∣ _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ 2^(2^(n-1)) from Nat.one_le_two_pow),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← eq_neg_iff_add_eq_zero]
  change (u-1)^(2^(n+1)) = -1
  rw [pow_succ',pow_mul,hi,mul_pow,h0,hh,mul_one]

/-- The universal root rules out compositeness while it meets the exclusion region. -/
theorem overlap {n : ℕ} (hn : 2 ≤ n) (h : 2^(n-2) ≤ n+2) :
    (Nat.fermatNumber n).Prime :=
  (root_criterion hn (j := n+1) h (by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h2 : n=1
      · subst n; decide
      have he : 2^(n-2) ≤ n+2 := by
        have hs : n+1-2 = n-2+1 := by omega
        rw [hs,pow_succ] at h
        omega
      have := ih (by omega) he
      rw [pow_succ]
      omega)).mpr ⟨_,fun hc => Nat.fermatNumber_ne_one n (hc.eq_one_of_dvd (guaranteed hn))⟩

end FermatDescent

