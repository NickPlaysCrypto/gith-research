import Mathlib

/-! A conditional rational height bound for x^4 + y^4 = c*z^4.
The sole analytic input is the exponent 5/4 instance of the rational abc
inequality from AbcInequalityRationals.lean (n=3). -/

namespace DiagonalQuartic
open UniqueFactorizationMonoid

/-- Same product and real exponent as the released rational abc statement at n=3. -/
def AbcQuarter (K : ℕ) : Prop :=
  ∀ a b t : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = t →
    (t : ℝ) ≤ (K : ℝ) * ((∏ p ∈ (a*b*t).primeFactors, p : ℕ) : ℝ) ^ (1 + 1 / (4 : ℝ))

theorem remove_real_power {K a b t : ℕ} (abc : AbcQuarter K)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (he : a+b=t) :
    t^8 ≤ K^8 * (radical (a*b*t))^10 := by
  have h := abc a b t ha hb hc he
  rw [← Nat.radical_eq_prod_primeFactors] at h
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ t by positivity) h 8
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), show (1 + 1 / (4:ℝ))*((8:ℕ):ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
  exact_mod_cast hp

/-- The prime divisors of the three abc terms already occur in x*y*rad(c)*z. -/
theorem radical_bound {x y c z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hz : 0 < z) :
    radical (x^4*y^4*(c*z^4)) ≤ x*y*(radical c*z) := by
  have hr := Nat.radical_pos c
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.radical_dvd_iff (by positivity)).2
  have h₁ : (x^4*y^4) ≠ 0 := by positivity
  have h₂ : c*z^4 ≠ 0 := by positivity
  have h₃ : x*y ≠ 0 := by positivity
  have h₄ : radical c*z ≠ 0 := by positivity
  rw [Nat.primeFactors_mul h₁ h₂, Nat.primeFactors_mul h₃ h₄,
    Nat.primeFactors_mul (pow_ne_zero 4 hx.ne') (pow_ne_zero 4 hy.ne'),
    Nat.primeFactors_mul hc.ne' (pow_ne_zero 4 hz.ne'), Nat.primeFactors_mul hx.ne' hy.ne',
    Nat.primeFactors_mul hr.ne' hz.ne', Nat.primeFactors_radical]
  simp [Nat.primeFactors_pow]

/-- Denominator bound at every height. Keeping rad(c) improves the estimate
    when the coefficient has repeated prime factors. -/
theorem denominator {K x y c z : ℕ} (abc : AbcQuarter K) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hz : 0 < z) (hcop : x.Coprime y) (eqn : x^4+y^4=c*z^4) :
    32 * c^3 * z^2 ≤ K^8 * (radical c)^10 := by
  have hpow := remove_real_power abc (pow_pos hx 4) (pow_pos hy 4)
    ((hcop.pow_left 4).pow_right 4) eqn
  have hrad := radical_bound hx hy hc hz
  have hxy : 2 * (x*y)^2 ≤ c*z^4 := by
    rw [← eqn]
    nlinarith [sq_nonneg ((x:ℤ)^2-y^2)]
  have hxy5 := Nat.pow_le_pow_left hxy 5
  have habc := hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 10))
  have hcancel : (32*c^3*z^2)*(c^5*z^30) ≤ (K^8*(radical c)^10)*(c^5*z^30) := calc
    _ = 32 * (c*z^4)^8 := by ring
    _ ≤ 32 * (K^8*(x*y*(radical c*z))^10) := Nat.mul_le_mul_left _ habc
    _ = (K^8*(radical c)^10*z^10) * (2*(x*y)^2)^5 := by ring
    _ ≤ (K^8*(radical c)^10*z^10) * (c*z^4)^5 := Nat.mul_le_mul_left _ hxy5
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hcancel (by positivity)

/-- For a fourth-power-free coefficient, a primitive solution has coprime
    first and second coordinates. -/
theorem primitive_coprime {c x y z : ℕ} (free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ c)
    (primitive : (x.gcd y).Coprime z) (eqn : x^4+y^4=c*z^4) : x.Coprime y := by
  by_contra hn
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpz : ¬ p ∣ z := by
    intro hz
    exact hp.not_dvd_one (primitive ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hz)
  have hd : p^4 ∣ c*z^4 := eqn ▸ dvd_add (pow_dvd_pow_of_dvd hpx 4) (pow_dvd_pow_of_dvd hpy 4)
  exact free p hp ((((hp.coprime_iff_not_dvd.mpr hpz).pow_left 4).pow_right 4).dvd_of_dvd_mul_right hd)

/-- Bound for the primitive projective height H=max(x,y,z); every ratio of
    nonzero coordinates has multiplicative height at most H. -/
theorem primitive_height {K c x y z : ℕ} (abc : AbcQuarter K) (hc : 0 < c)
    (hz : 0 < z) (free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ c)
    (primitive : (x.gcd y).Coprime z) (eqn : x^4+y^4=c*z^4) (hx : 0 < x) (hy : 0 < y) :
    1024*c^5*(max (max x y) z)^4 ≤ K^16*(radical c)^20 := by
  have hd := denominator abc hx hy hc hz (primitive_coprime free primitive eqn) eqn
  have hh : (max (max x y) z)^4 ≤ c*z^4 := by
    have hx₄ : x^4 ≤ c*z^4 := eqn ▸ Nat.le_add_right _ _
    have hy₄ : y^4 ≤ c*z^4 := eqn ▸ Nat.le_add_left _ _
    have hz₄ : z^4 ≤ c*z^4 := Nat.le_mul_of_pos_left _ hc
    grind
  calc
    _ ≤ 1024*c^5*(c*z^4) := Nat.mul_le_mul_left _ hh
    _ = (32*c^3*z^2)^2 := by ring
    _ ≤ (K^8*(radical c)^10)^2 := Nat.pow_le_pow_left hd 2
    _ = _ := by ring

/-- If the coefficient absorbs the abc constant, the height obeys a simple
    polynomial bound, which is stronger than the announced diagonal estimate. -/
theorem large_coefficient_height {K c x y z : ℕ} (abc : AbcQuarter K) (hc : 0 < c)
    (hz : 0 < z) (free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ c)
    (primitive : (x.gcd y).Coprime z) (eqn : x^4+y^4=c*z^4)
    (hx : 0 < x) (hy : 0 < y) (hK : K ≤ c) :
    max (max x y) z ≤ c^8 := by
  let H := max (max x y) z
  have h := primitive_height abc hc hz free primitive eqn hx hy
  have hrad := Nat.radical_le_self_iff.mpr hc.ne'
  have hcancel : H^4*c^5 ≤ (c^8)^4*c^5 := calc
    _ ≤ 1024*c^5*H^4 := by dsimp [H]; nlinarith only [Nat.zero_le (c^5*(max (max x y) z)^4)]
    _ ≤ K^16*(radical c)^20 := h
    _ ≤ c^16*c^20 := Nat.mul_le_mul (Nat.pow_le_pow_left hK 16) (Nat.pow_le_pow_left hrad 20)
    _ ≤ (c^8)^4*c^5 := by
      calc
        _ = c^36 := by ring
        _ ≤ c^37 := Nat.pow_le_pow_right hc (by decide)
        _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right hcancel (pow_pos hc 5))

/-- Works for signed coordinates and for ratios presented in unreduced form. -/
theorem ratio_height {a b : ℤ} {H : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : a.natAbs ≤ H) (hB : b.natAbs ≤ H) :
    Height.logHeight₁ ((a : ℚ)/b) ≤ Real.log H := by
  rw [Rat.logHeight₁_eq_log_max, ← Rat.divInt_eq_div]
  have hn := (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
  have hd := (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b))
  simp only [Int.natAbs_natCast] at hd
  apply Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (Rat.pos _) (le_max_right _ _))
  exact_mod_cast max_le ((Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hn).trans hA)
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd).trans hB)

/-- A zero coordinate contributes only the axis point at c=1. -/
theorem axis_point {c y z : ℕ} (hz : 0 < z) (free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ c)
    (primitive : y.Coprime z) (eqn : y^4 = c*z^4) : z=1 ∧ y=1 ∧ c=1 := by
  have hdiv : z^4 ∣ y^4 := eqn ▸ dvd_mul_left _ _
  have hzy := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hdiv
  have hone : z ∣ 1 := primitive ▸ Nat.dvd_gcd hzy (dvd_refl z)
  obtain rfl : z=1 := Nat.eq_one_of_dvd_one hone
  simp only [one_pow, mul_one] at eqn
  have hone' : y=1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    exact free p hp (eqn ▸ pow_dvd_pow_of_dvd hd 4)
  simp_all

/-- The smooth-plane formula specialized to Q and the model with coefficient c.
    Here a,b are signed nonzero coordinates from a primitive representative,
    or any signed integers of at most the same absolute size. -/
theorem announced_ratio_large_coefficient {K c x y z : ℕ} {a b : ℤ}
    (abc : AbcQuarter K) (hc : 0 < c) (hz : 0 < z)
    (free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ c) (primitive : (x.gcd y).Coprime z)
    (eqn : x^4+y^4=c*z^4) (hx : 0 < x) (hy : 0 < y) (hK : K ≤ c)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : a.natAbs ≤ max (max x y) z) (hB : b.natAbs ≤ max (max x y) z) :
    Height.logHeight₁ ((a : ℚ)/b) ≤
      (60 : ℝ)^(2*10^8 : ℕ)*(1+Real.log c) + (60 : ℝ)^(4*10^15 : ℕ) := by
  have h := large_coefficient_height abc hc hz free primitive eqn hx hy hK
  have hlog := ratio_height ha hb (hA.trans h) (hB.trans h)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  have hn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  have hbase : (8 : ℝ) ≤ 60^(2*10^8 : ℕ) := calc
    (8 : ℝ) ≤ (60:ℝ)^(1:ℕ) := by norm_num
    _ ≤ 60^(2*10^8 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
  calc
    _ ≤ 8*Real.log c := by simpa using hlog
    _ ≤ (60:ℝ)^(2*10^8 : ℕ)*Real.log c := mul_le_mul_of_nonneg_right hbase hn
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (by linarith : Real.log c ≤ 1+Real.log c) (by positivity))
      exact le_add_of_nonneg_right (by positivity)

/-- Compare the two log-height terms without constructing either tower. -/
theorem compare_exponents (m n e : ℕ) (hm : m+1 ≤ n) (he : 6*n+1 ≤ e) :
    (60:ℝ)^m*(1+Real.log 17) + 60^n < 4*((2:ℝ)^e*Real.log 2) := by
  have h₁ : (60:ℝ)^m*(1+Real.log 17) ≤ 60^n := calc
    (60:ℝ)^m*(1+Real.log 17) ≤ 60^m*60 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (17:ℝ))]) (by positivity)
    _ = 60^(m+1) := (pow_succ _ _).symm
    _ ≤ 60^n := pow_le_pow_right₀ (by norm_num) hm
  have h₂ : (60:ℝ)^n ≤ 2^(6*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (60:ℝ) ≤ 2^6) n
  calc
    _ ≤ 2^(6*n) + 2^(6*n) := add_le_add (h₁.trans h₂) h₂
    _ = 2^(6*n+1) := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^e := pow_le_pow_right₀ (by norm_num) he
    _ < (2:ℝ)^e*(4*Real.log 2) := lt_mul_of_one_lt_right (by positivity) (by linarith [Real.log_two_gt_d9])
    _ = _ := by ring

/-- K = 2^(2^(2^126)) at n=3 in the announced rational abc statement.
    The right side is 4*log K, expressed without a huge integer literal. -/
theorem constant_gap_at_17 :
    (60:ℝ)^(2*10^8 : ℕ)*(1+Real.log 17) + 60^(4*10^15 : ℕ) <
    4*((2:ℝ)^(2^126 : ℕ)*Real.log 2) := by
  exact compare_exponents _ _ _ (by decide) (by decide)

end DiagonalQuartic
