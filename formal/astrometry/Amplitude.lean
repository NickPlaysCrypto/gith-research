import Mathlib

/- Caution: bounded single-lined two-body model. Angular photocentre
semimajor axis is taken to trace the same primary as the RV measurements.
Velocities km/s, period days, parallax and axis mas, inclination degrees.
The two phases and the constant offset can be different for every pair. -/
namespace Amplitude

noncomputable def K (p e par axis i : ℝ) : ℝ :=
  2*Real.pi*149597870.7*axis*Real.sin (i*Real.pi/180) /
    (p*86400*par*Real.sqrt (1-e^2))

def pair (k x ex y ey : ℝ) : Prop :=
  ∃ g u v : ℝ, |x-g-k*Real.cos u| ≤ 4*ex+0.00001 ∧
    |y-g-k*Real.cos v| ≤ 4*ey+0.00001

theorem span (k x ex y ey : ℝ) (h : pair k x ex y ey) (hk : 0 ≤ k) :
    x-y ≤ 2*k + 4*(ex+ey)+0.00002 := by
  obtain ⟨g,u,v,hx,hy⟩ := h
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1,
    mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one u)).2 hk,
    mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one v)).1 hk]

theorem envelope (p e par axis i p₀ e₀ d₀ a₀ s₀ z bound : ℝ)
    (hP : 0 < p₀) (hp : p₀ ≤ p) (hD : 0 < d₀) (hd : d₀ ≤ par)
    (ha : 0 ≤ axis) (hu : axis ≤ a₀)
    (he : 0 ≤ e) (he' : e ≤ e₀) (hz : 0 < z) (hzz : z^2 ≤ 1-e₀^2)
    (hs : 0 ≤ Real.sin (i*Real.pi/180)) (hs' : Real.sin (i*Real.pi/180) ≤ s₀)
    (hb : 0 ≤ bound)
    (cross : 2*3.15*149597870.7*a₀*s₀ ≤ bound*(p₀*86400*d₀*z)) :
    0 ≤ K p e par axis i ∧ K p e par axis i ≤ bound := by
  have hm : z ≤ Real.sqrt (1-e^2) := by
    have h1 : z^2 ≤ 1-e^2 := by nlinarith
    simpa [Real.sqrt_sq hz.le] using Real.sqrt_le_sqrt h1
  have hpd := hP.trans_le hp
  have hdd := hD.trans_le hd
  have hrd := hz.trans_le hm
  unfold K
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < p*86400*par*Real.sqrt (1-e^2))).mpr ?_⟩
  calc
    _ ≤ 2*3.15*149597870.7*a₀*s₀ := by
      have hA := ha.trans hu
      have hS := hs.trans hs'
      gcongr
      exact Real.pi_lt_d2.le
    _ ≤ _ := cross
    _ ≤ _ := by gcongr

theorem case16124544179946112 (p e par axis i : ℝ)
    (hp : 68.26 ≤ p) (hd : 8.546 ≤ par)
    (ha : 0 ≤ axis) (hu : axis ≤ 0.845)
    (he : 0 ≤ e) (he' : e ≤ 0.682) (hi : 0 ≤ i) (hi' : i ≤ 60) :
    K p e par axis i ≤ 18.81 ∧
    ¬pair (K p e par axis i) 14.922423 0.821752 (-29.667814) 0.749757 ∧
    ¬pair (K p e par axis i) 17.006536 0.744545 (-28.752228) 0.870656 := by
  have ha1 : i*Real.pi/180 ≤ Real.pi/3 := by
    linarith only [mul_le_mul_of_nonneg_right hi' Real.pi_pos.le]
  have ha0 : 0 ≤ i*Real.pi/180 := by positivity
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hs' : Real.sin (i*Real.pi/180) ≤ 0.87 := by
    apply (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) ha1).trans
    rw [Real.sin_pi_div_three, div_le_iff₀ (by norm_num : (0:ℝ)<2), Real.sqrt_le_iff]
    norm_num
  obtain ⟨hk,hb⟩ := envelope p e par axis i 68.26 0.682 8.546 0.845 0.87 0.731 18.81
    (by norm_num) hp (by norm_num) hd ha hu he he' (by norm_num) (by norm_num)
    hs hs' (by norm_num) (by norm_num)
  refine ⟨hb,?_,?_⟩
  all_goals
    intro h
    linarith only [span _ _ _ _ _ h hk,hb]

theorem case20478992478455936 (p e par axis i : ℝ)
    (hp : 586.41 ≤ p) (hd : 3.981 ≤ par)
    (ha : 0 ≤ axis) (hu : axis ≤ 3.2)
    (he : 0 ≤ e) (he' : e ≤ 0.07) (hi : 112.5 ≤ i) (hi' : i ≤ 180) :
    K p e par axis i ≤ 13.95 ∧
    ¬pair (K p e par axis i) 14.630154 0.570270 (-19.120712) 0.804376 ∧
    ¬pair (K p e par axis i) 14.565172 0.546589 (-22.375067) 0.736668 := by
  have ha1 : Real.pi-i*Real.pi/180 ≤ Real.pi/2-Real.pi/8 := by
    linarith only [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  have ha0 : 0 ≤ Real.pi-i*Real.pi/180 := by
    linarith only [mul_le_mul_of_nonneg_right hi' Real.pi_pos.le]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ i*Real.pi/180 by
    have : 0 ≤ i := by linarith
    positivity) (by linarith)
  have hs' : Real.sin (i*Real.pi/180) ≤ 0.93 := by
    rw [← Real.sin_pi_sub (i*Real.pi/180)]
    apply (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) ha1).trans
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_eight,
      div_le_iff₀ (by norm_num : (0:ℝ)<2), Real.sqrt_le_iff]
    constructor
    · norm_num
    have h : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  obtain ⟨hk,hb⟩ := envelope p e par axis i 586.41 0.07 3.981 3.2 0.93 0.997 13.95
    (by norm_num) hp (by norm_num) hd ha hu he he' (by norm_num) (by norm_num)
    hs hs' (by norm_num) (by norm_num)
  refine ⟨hb,?_,?_⟩
  all_goals
    intro h
    linarith only [span _ _ _ _ _ h hk,hb]

/- Alternative hypothesis: two stars with constant light fractions, the
spectrograph traces one star, the angular orbit traces the centre of light.
Then Kphoto = |1 - ratio| * Kstar with ratio = secondary light fraction
divided by secondary mass fraction. Assume this relation, do not infer
the spectral origin, a companion mass, or an absolute flux fraction. -/
theorem light (k ratio cap floor limit : ℝ)
    (h : |1-ratio| * k ≤ cap) (hfloor : 0 < floor) (hk : floor ≤ k)
    (hs : cap < (1-limit) * floor) :
    limit < ratio := by
  by_contra! bad
  have le : 1-limit ≤ |1-ratio| := by linarith [le_abs_self (1-ratio)]
  exact (not_lt_of_ge ((mul_le_mul le hk hfloor.le (abs_nonneg _)).trans h)) hs

theorem light16124544179946112 (k ratio : ℝ) (hk : 0 ≤ k)
    (h : |1-ratio| * k ≤ 18.81)
    (fit : pair k 17.006536 0.744545 (-29.667814) 0.749757) :
    0.075 < ratio := by
  apply light k ratio 18.81 20.348561 0.075 h (by norm_num) _ (by norm_num)
  linarith only [span _ _ _ _ _ fit hk]

theorem light20478992478455936 (k ratio : ℝ) (hk : 0 ≤ k)
    (h : |1-ratio| * k ≤ 13.95)
    (fit : pair k 14.565172 0.546589 (-22.375067) 0.736668) :
    0.122 < ratio := by
  apply light k ratio 13.95 15.9035955 0.122 h (by norm_num) _ (by norm_num)
  linarith only [span _ _ _ _ _ fit hk]

end Amplitude
