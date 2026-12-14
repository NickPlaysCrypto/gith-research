import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib.Tactic.Eval

open Finset
namespace OMA.Finite542Modular

-- ============================================================================
-- Section 1: Constants, integer ceiling division, log & harmonic bounds
-- ============================================================================

def SINV : ℕ := 1000000000
def STOT : ℕ := 1000000000000

def ceilDiv (p q : ℕ) : ℕ := (p + q - 1) / q
def cdivZ (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

lemma div_le_ceilDiv {p q : ℕ} (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (ceilDiv p q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have hnat : p ≤ ceilDiv p q * q := by
    unfold ceilDiv
    have h1 := Nat.div_add_mod (p + q - 1) q
    have h2 := Nat.mod_lt (p + q - 1) hq
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast hnat

lemma le_mul_cdivZ {a : ℤ} {b : ℕ} (hb : 0 < b) :
    a ≤ (b : ℤ) * cdivZ a b := by
  dsimp only [cdivZ]
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hmod : 0 ≤ (-a) % (b : ℤ) := Int.emod_nonneg (-a) hbZ.ne'
  have hdiv : (b : ℤ) * ((-a) / (b : ℤ)) + (-a) % (b : ℤ) = -a := Int.mul_ediv_add_emod (-a) (b : ℤ)
  linarith

lemma div_le_cdivZ_div {a : ℤ} {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivZ a b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hR : (a : ℝ) ≤ (b : ℝ) * (cdivZ a b : ℝ) := by exact_mod_cast (le_mul_cdivZ (a := a) hb)
  linarith

lemma one_sub_inv_le_log {r : ℝ} (hr : 0 < r) :
    1 - 1 / r ≤ Real.log r := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / r by positivity)
  rw [Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub] at h
  linarith

lemma log_one_add_div_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  let h : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have h1s : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    have hdl1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hdl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact ((hdl1.sub hdl2).sub hd1).congr_deriv (by field_simp [h1p, h1m, h1s]; ring)
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      have h1s : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
      rw [(hderiv t htI).deriv]; positivity
  have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at h0x; linarith

lemma log_one_add_div_one_sub_le_deg3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + (2 / 3 : ℝ) * x ^ 3 / (1 - x ^ 2) := by
  let h : ℝ → ℝ := fun t =>
    2 * t + (2 / 3 : ℝ) * t ^ 3 / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h ((4 / 3 : ℝ) * t ^ 4 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have h1s : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd3_num : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd3 := hd3_num.div hd_den h1s
    have hdl1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hdl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    exact ((hd1.add hd3).sub (hdl1.sub hdl2)).congr_deriv (by field_simp [h1p, h1m, h1s]; ring)
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hderiv t (interior_subset ht)).deriv]; positivity
  have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at h0x; linarith

lemma log_one_add_div_one_sub_le_deg7 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * x + (2 / 3 : ℝ) * x ^ 3 + (2 / 5 : ℝ) * x ^ 5 + (2 / 7 : ℝ) * x ^ 7 / (1 - x ^ 2) := by
  let h : ℝ → ℝ := fun t =>
    2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7 / (1 - t ^ 2) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt h ((4 / 7 : ℝ) * t ^ 8 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have h1s : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd3 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    have hd5 : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * t ^ 5) (2 * t ^ 4) t :=
      ((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
    have hd7_num : HasDerivAt (fun t : ℝ => (2 / 7 : ℝ) * t ^ 7) (2 * t ^ 6) t :=
      ((hasDerivAt_pow 7 t).const_mul (2 / 7 : ℝ)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd7 := hd7_num.div hd_den h1s
    have hdl1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hdl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    exact ((((hd1.add hd3).add hd5).add hd7).sub (hdl1.sub hdl2)).congr_deriv
      (by field_simp [h1p, h1m, h1s]; ring)
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hderiv t (interior_subset ht)).deriv]; positivity
  have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at h0x; linarith

lemma log_one_add_div_one_sub_ge_deg5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x + (2 / 3 : ℝ) * x ^ 3 + (2 / 5 : ℝ) * x ^ 5 ≤ Real.log ((1 + x) / (1 - x)) := by
  let h : ℝ → ℝ := fun t =>
    (Real.log (1 + t) - Real.log (1 - t)) - (2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (2 * t ^ 6 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have h1s : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    have hdl1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hdl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd3 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    have hd5 : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * t ^ 5) (2 * t ^ 4) t :=
      ((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
    exact ((hdl1.sub hdl2).sub ((hd1.add hd3).add hd5)).congr_deriv
      (by field_simp [h1p, h1m, h1s]; ring)
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      have h1s : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
      rw [(hderiv t htI).deriv]; positivity
  have h0x := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at h0x; linarith

lemma H_le_log_mid {A B : ℕ} (_hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ j ∈ Ioc A B, (1 : ℝ) / (j : ℝ) ≤
      Real.log ((B : ℝ) + 1 / 2) - Real.log ((A : ℝ) + 1 / 2) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm]
    have hmR : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hx0 : (0 : ℝ) ≤ 1 / (2 * ((m : ℝ) + 1)) := by positivity
    have hx1 : (1 : ℝ) / (2 * ((m : ℝ) + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hstep := log_one_add_div_one_sub_ge hx0 hx1
    have hrat : (1 + 1 / (2 * ((m : ℝ) + 1))) / (1 - 1 / (2 * ((m : ℝ) + 1))) =
        (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2) := by
      have h1 : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
      have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      have h3 : (0 : ℝ) < 1 - 1 / (2 * ((m : ℝ) + 1)) := by linarith
      rw [div_eq_div_iff h3.ne' h1.ne']; push_cast; field_simp [h2.ne']; ring
    rw [hrat, Real.log_div (by positivity) (by positivity)] at hstep
    have hmul : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m + 1 : ℕ) : ℝ) := by push_cast; field_simp
    linarith

lemma log_mid_sub_H_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B : ℝ) + 1 / 2) - Real.log ((A : ℝ) + 1 / 2) - ∑ j ∈ Ioc A B, (1 : ℝ) / (j : ℝ) ≤
      1 / (24 * (A : ℝ) ^ 2) := by
  suffices h :
      Real.log ((B : ℝ) + 1 / 2) - Real.log ((A : ℝ) + 1 / 2) - ∑ j ∈ Ioc A B, (1 : ℝ) / (j : ℝ) ≤
        1 / (24 * (A : ℝ) ^ 2) - 1 / (24 * (B : ℝ) ^ 2) by
    have hB0 : (0 : ℝ) ≤ 1 / (24 * (B : ℝ) ^ 2) := by positivity
    linarith
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    set y : ℝ := (m : ℝ) + 1
    have hy2 : (2 : ℝ) ≤ y := by linarith
    have hx0 : (0 : ℝ) ≤ 1 / (2 * y) := by positivity
    have hx1 : (1 : ℝ) / (2 * y) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hstep := log_one_add_div_one_sub_le_deg3 hx0 hx1
    have hrat : (1 + 1 / (2 * y)) / (1 - 1 / (2 * y)) =
        (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2) := by
      have h1 : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
      have h2 : (0 : ℝ) < 2 * y := by positivity
      have h3 : (0 : ℝ) < 1 - 1 / (2 * y) := by linarith
      rw [div_eq_div_iff h3.ne' h1.ne']; dsimp only [y] at *; push_cast; field_simp [h2.ne']; ring
    rw [hrat, Real.log_div (by positivity) (by positivity)] at hstep
    have hterm : 2 * (1 / (2 * y)) + (2 / 3 : ℝ) * (1 / (2 * y)) ^ 3 / (1 - (1 / (2 * y)) ^ 2) =
        1 / ((m + 1 : ℕ) : ℝ) + 1 / (12 * y * (y ^ 2 - 1 / 4)) := by
      have hy0 : y ≠ 0 := by linarith
      have hden : 4 * y ^ 2 - 1 ≠ 0 := by nlinarith
      dsimp only [y] at *; push_cast; field_simp; ring
    rw [hterm] at hstep
    have htele_step : 1 / (12 * y * (y ^ 2 - 1 / 4)) ≤
        1 / (24 * (m : ℝ) ^ 2) - 1 / (24 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      have hdiff_eq : 1 / (24 * (m : ℝ) ^ 2) - 1 / (24 * ((m + 1 : ℕ) : ℝ) ^ 2) =
          (2 * y - 1) / (24 * (m : ℝ) ^ 2 * y ^ 2) := by
        dsimp only [y]; push_cast; field_simp; ring
      rw [hdiff_eq, div_le_div_iff₀ (by nlinarith) (by positivity)]
      have hm_eq : (m : ℝ) = y - 1 := by dsimp only [y]; ring
      rw [hm_eq]; nlinarith
    linarith

lemma tail_harm_le {N N' : ℕ} (hN : 1 ≤ N) (hNN : N ≤ N') :
    ∑ m ∈ Ioc N N', (1 : ℝ) / (m : ℝ) ≤ 2 * ((N' - N : ℕ) : ℝ) / (2 * (N : ℝ) + 1) := by
  have h1 := H_le_log_mid hN hNN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : Real.log ((N' : ℝ) + 1 / 2) - Real.log ((N : ℝ) + 1 / 2) =
      Real.log (((N' : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2)) :=
    (Real.log_div (by positivity) (by positivity)).symm
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((N' : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2) by positivity)
  have hsub : ((N' - N : ℕ) : ℝ) = (N' : ℝ) - (N : ℝ) := Nat.cast_sub hNN
  have h4 : ((N' : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2) - 1 = 2 * ((N' - N : ℕ) : ℝ) / (2 * (N : ℝ) + 1) := by
    rw [hsub]; field_simp [show (N : ℝ) + 1 / 2 ≠ 0 by linarith, show 2 * (N : ℝ) + 1 ≠ 0 by linarith]; ring
  linarith

def logUB7 (p q : ℕ) : ℕ :=
  let a := p - q
  let b := p + q
  let c4 := 4 * q * p
  let b2 := b * b
  let a2 := a * a
  let num := 2 * a * (105 * c4 * b2 * b2 + 35 * c4 * a2 * b2 + 21 * c4 * a2 * a2 + 15 * a2 * a2 * a2)
  let den := 105 * c4 * b2 * b2 * b
  ceilDiv (STOT * num) den

lemma log_div_le_logUB7 {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    Real.log ((p : ℝ) / (q : ℝ)) ≤ (logUB7 p q : ℝ) / (STOT : ℝ) := by
  let a := p - q
  let b := p + q
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hx0 : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg ha_pos.le hb_pos.le
  have hx1 : (a : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hb_pos]; exact_mod_cast (by omega : a < b)
  have hstep := log_one_add_div_one_sub_le_deg7 hx0 hx1
  have haR : (a : ℝ) = (p : ℝ) - (q : ℝ) := by dsimp only [a]; exact Nat.cast_sub (by omega)
  have hbR : (b : ℝ) = (p : ℝ) + (q : ℝ) := by dsimp only [b]; push_cast; ring
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrat : (1 + (a : ℝ) / (b : ℝ)) / (1 - (a : ℝ) / (b : ℝ)) = (p : ℝ) / (q : ℝ) := by
    rw [haR, hbR]; field_simp [hqR, hb_pos.ne']; ring
  rw [hrat] at hstep
  let c4 := 4 * q * p
  let b2 := b * b
  let a2 := a * a
  let num := 2 * a * (105 * c4 * b2 * b2 + 35 * c4 * a2 * b2 + 21 * c4 * a2 * a2 + 15 * a2 * a2 * a2)
  let den := 105 * c4 * b2 * b2 * b
  have hc4_pos : 0 < c4 := Nat.mul_pos (Nat.mul_pos (by decide) hq) (by omega)
  have hb_p : 0 < b := by omega
  have hb2_pos : 0 < b2 := Nat.mul_pos hb_p hb_p
  have hden_pos : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hc4_pos) hb2_pos) hb2_pos) hb_p
  have hc4_eq : ((c4 : ℕ) : ℝ) = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
    dsimp only [c4]; push_cast; rw [haR, hbR]; ring
  have hc4_ne : ((c4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hc4_pos.ne'
  have hfrac : 2 * ((a : ℝ) / (b : ℝ)) + (2 / 3 : ℝ) * ((a : ℝ) / (b : ℝ)) ^ 3 +
      (2 / 5 : ℝ) * ((a : ℝ) / (b : ℝ)) ^ 5 +
      (2 / 7 : ℝ) * ((a : ℝ) / (b : ℝ)) ^ 7 / (1 - ((a : ℝ) / (b : ℝ)) ^ 2) =
      (num : ℝ) / (den : ℝ) := by
    have h1mx : 1 - ((a : ℝ) / (b : ℝ)) ^ 2 = ((c4 : ℕ) : ℝ) / (b : ℝ) ^ 2 := by
      rw [hc4_eq]; field_simp
    rw [h1mx]; dsimp only [num, den, b2, a2]; push_cast; field_simp [hb_pos.ne', hc4_ne]; ring
  have hceil := div_le_ceilDiv (p := STOT * num) (q := den) hden_pos
  have hdiv : (num : ℝ) / (den : ℝ) ≤ (logUB7 p q : ℝ) / (STOT : ℝ) := by
    rw [le_div_iff₀ (by norm_num [STOT] : (0 : ℝ) < STOT)]
    have : (num : ℝ) / (den : ℝ) * (STOT : ℝ) = ((STOT * num : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
    rw [this]; exact hceil
  linarith

def logLB5 (p q : ℕ) : ℕ :=
  let a := p - q
  let b := p + q
  let b2 := b * b
  let a2 := a * a
  let num := 2 * a * (15 * b2 * b2 + 5 * a2 * b2 + 3 * a2 * a2)
  let den := 15 * b2 * b2 * b
  (STOT * num) / den

lemma logLB5_le_log_div {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    (logLB5 p q : ℝ) / (STOT : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) := by
  let a := p - q
  let b := p + q
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hx0 : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg ha_pos.le hb_pos.le
  have hx1 : (a : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hb_pos]; exact_mod_cast (by omega : a < b)
  have hstep := log_one_add_div_one_sub_ge_deg5 hx0 hx1
  have haR : (a : ℝ) = (p : ℝ) - (q : ℝ) := by dsimp only [a]; exact Nat.cast_sub (by omega)
  have hbR : (b : ℝ) = (p : ℝ) + (q : ℝ) := by dsimp only [b]; push_cast; ring
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrat : (1 + (a : ℝ) / (b : ℝ)) / (1 - (a : ℝ) / (b : ℝ)) = (p : ℝ) / (q : ℝ) := by
    rw [haR, hbR]; field_simp [hqR, hb_pos.ne']; ring
  rw [hrat] at hstep
  let b2 := b * b
  let a2 := a * a
  let num := 2 * a * (15 * b2 * b2 + 5 * a2 * b2 + 3 * a2 * a2)
  let den := 15 * b2 * b2 * b
  have hb_p : 0 < b := by omega
  have hb2_pos : 0 < b2 := Nat.mul_pos hb_p hb_p
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb2_pos) hb2_pos) hb_p
  have hfrac : 2 * ((a : ℝ) / (b : ℝ)) + (2 / 3 : ℝ) * ((a : ℝ) / (b : ℝ)) ^ 3 +
      (2 / 5 : ℝ) * ((a : ℝ) / (b : ℝ)) ^ 5 = (num : ℝ) / (den : ℝ) := by
    dsimp only [num, den, b2, a2]; push_cast; field_simp [hb_pos.ne']; ring
  have hfl : (logLB5 p q : ℝ) ≤ ((STOT * num : ℕ) : ℝ) / (den : ℝ) := by
    dsimp only [logLB5]
    rw [le_div_iff₀ (by exact_mod_cast hden_pos : (0 : ℝ) < den)]
    exact_mod_cast Nat.div_mul_le_self (STOT * num) den
  have hfin : (logLB5 p q : ℝ) / (STOT : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [div_le_iff₀ (by norm_num [STOT] : (0 : ℝ) < STOT)]
    have : (num : ℝ) / (den : ℝ) * (STOT : ℝ) = ((STOT * num : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
    rw [this]; exact hfl
  linarith

lemma one_mem_case {n : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) (h1 : 1 ∈ A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  have heq : A = {1} := by
    apply Finset.Subset.antisymm
    · intro a ha
      rw [mem_singleton]
      by_contra hne
      have h2 : n < Nat.lcm a 1 := hA.2 ha h1 hne
      rw [Nat.lcm_one_right] at h2
      have h3 := (mem_Icc.mp (hA.1 ha)).2
      omega
    · simpa using h1
  simp [heq]

lemma lcmFree_filter_le {n N : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A) (hNn : N ≤ n) :
    Erdos542.IsLcmFree N (A.filter (· ≤ N)) := by
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [mem_filter] at ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hA.1 ha.1)).1, ha.2⟩
  · rw [Finset.mem_coe, mem_filter] at ha hb
    exact lt_of_le_of_lt hNn (hA.2 ha.1 hb.1 hab)

lemma anchor_split {n N N' : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A) (hhi : n ≤ N') :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      (∑ a ∈ A.filter (· ≤ N), (1 : ℝ) / (a : ℝ)) + ∑ m ∈ Ioc N N', (1 : ℝ) / (m : ℝ) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not A (· ≤ N) (fun a => (1 : ℝ) / (a : ℝ))).symm
  rw [hpart]
  have hsub : A.filter (fun a => ¬ a ≤ N) ⊆ Ioc N N' := by
    intro a ha
    rw [mem_filter] at ha
    have haN := (mem_Icc.mp (hA.1 ha.1)).2
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have htail := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => show (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) by positivity)
  linarith


-- ============================================================================
-- Section 2: Engine 1 — Exact D=0 finite anchor-extension (`12 ≤ n ≤ 1007`)
-- ============================================================================


end OMA.Finite542Modular
