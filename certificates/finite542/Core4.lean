import Core3

open Finset
namespace OMA.Finite542Modular
def concStepErrPos (N L h1 : ℕ) (dc : ℤ) : ℤ :=
  if dc == 0 then 0
  else
    let Bk := N / L
    let A := 2 * N / (L * h1)
    if 0 < dc then
      let dp := dc.toNat
      cdivZ ((dp : ℤ) * ((2 * Bk + 1 : ℕ) * L - 2 * N) * (STOT : ℤ)) (2 * N * L) +
      cdivZ ((dp : ℤ) * (4 * N - (2 * A + 1 : ℕ) * L * h1) * (STOT : ℤ)) ((2 * A + 1) * L * L * h1)
    else
      let dm := (-dc).toNat
      cdivZ ((dm : ℤ) * (2 * N - (2 * Bk + 1 : ℕ) * L) * (STOT : ℤ)) ((2 * Bk + 1) * L * L) +
      cdivZ ((dm : ℤ) * ((2 * A + 1 : ℕ) * L * h1 - 4 * N) * (STOT : ℤ)) (4 * N * L) +
      (ceilDiv (dm * STOT) (24 * L * A * A) : ℤ)

def concStepErrNeg (N L h1 : ℕ) (dc : ℤ) : ℤ :=
  concStepErrPos N L h1 (-dc)

lemma concStepErrPos_sound {N L h1 : ℕ} {dc : ℤ}
    (hL : 0 < L) (hh1 : 2 ≤ h1) (hA : dc ≠ 0 → 1 ≤ 2 * N / (L * h1)) :
    ((dc : ℝ) / (L : ℝ)) *
      ((∑ j ∈ Ioc (2 * N / (L * h1)) (N / L), (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)) ≤
      (concStepErrPos N L h1 dc : ℝ) / (STOT : ℝ) := by
  by_cases hdc : dc = 0
  · subst hdc; simp [concStepErrPos]
  · have hne : (dc == 0) = false := by simp [hdc]
    let A := 2 * N / (L * h1)
    let Bk := N / L
    have hA1 : 1 ≤ A := hA hdc
    have hLh1_pos : 0 < L * h1 := Nat.mul_pos hL (by omega)
    have hLh1_le : L * h1 ≤ 2 * N := by have := (Nat.le_div_iff_mul_le hLh1_pos).mp hA1; omega
    have hN_pos : 0 < N := by nlinarith
    have hAB : A ≤ Bk := by
      dsimp only [A, Bk]
      have h1' : 2 * N / (L * 2) = N / L := by rw [Nat.mul_comm L 2, Nat.mul_div_mul_left N L (by omega)]
      rw [← h1']; exact Nat.div_le_div_left (Nat.mul_le_mul_left L hh1) (Nat.mul_pos hL (by omega))
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hh1R : (0 : ℝ) < h1 := by exact_mod_cast (by omega : 0 < h1)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    let rB : ℝ := ((2 * (Bk : ℝ) + 1) * (L : ℝ)) / (2 * (N : ℝ))
    let rA : ℝ := ((2 * (A : ℝ) + 1) * (L : ℝ) * (h1 : ℝ)) / (4 * (N : ℝ))
    have hrB_pos : 0 < rB := by positivity
    have hrA_pos : 0 < rA := by positivity
    have hlog_id : Real.log ((Bk : ℝ) + 1 / 2) - Real.log ((A : ℝ) + 1 / 2) - Real.log ((h1 : ℝ) / 2) =
        Real.log rB - Real.log rA := by
      have hrat : (((Bk : ℝ) + 1 / 2) / ((A : ℝ) + 1 / 2)) / ((h1 : ℝ) / 2) = rB / rA := by
        dsimp only [rB, rA]; field_simp [hLR.ne', hh1R.ne', hNR.ne']; ring
      have h1' : Real.log ((Bk : ℝ) + 1 / 2) - Real.log ((A : ℝ) + 1 / 2) =
          Real.log (((Bk : ℝ) + 1 / 2) / ((A : ℝ) + 1 / 2)) :=
        (Real.log_div (by positivity) (by positivity)).symm
      rw [h1', ← Real.log_div (by positivity) (by positivity), hrat, Real.log_div hrB_pos.ne' hrA_pos.ne']
    unfold concStepErrPos; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hdc with hlt | hgt
    · rw [if_neg (by omega : ¬ 0 < dc)]
      let dm := (-dc).toNat
      have hdc_eq : (dc : ℝ) = -(dm : ℝ) := by
        have hZ : dc = -(dm : ℤ) := by dsimp only [dm]; omega
        exact_mod_cast hZ
      rw [hdc_eq]
      have hH := log_mid_sub_H_le hA1 hAB
      have hlbB := one_sub_inv_le_log hrB_pos
      have hubA := Real.log_le_sub_one_of_pos hrA_pos
      have hnegR : -((∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)) ≤
          (1 / rB - 1) + (rA - 1) + 1 / (24 * (A : ℝ) ^ 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hnegR (show (0 : ℝ) ≤ (dm : ℝ) / (L : ℝ) by positivity)
      have ht1 : (dm : ℝ) / (L : ℝ) * (1 / rB - 1) =
          (((dm : ℤ) * (2 * N - (2 * Bk + 1 : ℕ) * L) * (STOT : ℤ) : ℤ) : ℝ) /
            (((2 * Bk + 1) * L * L : ℕ) : ℝ) / (STOT : ℝ) := by
        dsimp only [rB]; push_cast
        have h2B : 2 * (Bk : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hLR.ne', hNR.ne', h2B, (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
      have ht2 : (dm : ℝ) / (L : ℝ) * (rA - 1) =
          (((dm : ℤ) * ((2 * A + 1 : ℕ) * L * h1 - 4 * N) * (STOT : ℤ) : ℤ) : ℝ) /
            ((4 * N * L : ℕ) : ℝ) / (STOT : ℝ) := by
        dsimp only [rA]; push_cast
        field_simp [hLR.ne', hNR.ne', (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
      have ht3 : (dm : ℝ) / (L : ℝ) * (1 / (24 * (A : ℝ) ^ 2)) =
          ((dm * STOT : ℕ) : ℝ) / ((24 * L * A * A : ℕ) : ℝ) / (STOT : ℝ) := by
        push_cast; field_simp [hLR.ne', (show (A : ℝ) ≠ 0 by positivity), (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
      have hc1 := div_le_div_of_nonneg_right
        (div_le_cdivZ_div (a := (dm : ℤ) * (2 * N - (2 * Bk + 1 : ℕ) * L) * (STOT : ℤ))
          (b := (2 * Bk + 1) * L * L) (by positivity)) (by norm_num [STOT] : (0 : ℝ) ≤ STOT)
      have hc2 := div_le_div_of_nonneg_right
        (div_le_cdivZ_div (a := (dm : ℤ) * ((2 * A + 1 : ℕ) * L * h1 - 4 * N) * (STOT : ℤ))
          (b := 4 * N * L) (by positivity)) (by norm_num [STOT] : (0 : ℝ) ≤ STOT)
      have hc3 := div_le_div_of_nonneg_right
        (div_le_ceilDiv (p := dm * STOT) (q := 24 * L * A * A) (by positivity)) (by norm_num [STOT] : (0 : ℝ) ≤ STOT)
      have hrew : -(dm : ℝ) / (L : ℝ) * ((∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)) =
          (dm : ℝ) / (L : ℝ) * (-((∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2))) := by ring
      have hdist : (dm : ℝ) / (L : ℝ) * ((1 / rB - 1) + (rA - 1) + 1 / (24 * (A : ℝ) ^ 2)) =
          (dm : ℝ) / (L : ℝ) * (1 / rB - 1) + (dm : ℝ) / (L : ℝ) * (rA - 1) +
            (dm : ℝ) / (L : ℝ) * (1 / (24 * (A : ℝ) ^ 2)) := by ring
      rw [Int.cast_add, Int.cast_add, Int.cast_natCast, add_div, add_div]
      change -(dm : ℝ) / (L : ℝ) * ((∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)) ≤
        (cdivZ ((dm : ℤ) * (2 * N - (2 * Bk + 1 : ℕ) * L) * (STOT : ℤ)) ((2 * Bk + 1) * L * L) : ℝ) / (STOT : ℝ) +
        (cdivZ ((dm : ℤ) * ((2 * A + 1 : ℕ) * L * h1 - 4 * N) * (STOT : ℤ)) (4 * N * L) : ℝ) / (STOT : ℝ) +
        (ceilDiv (dm * STOT) (24 * L * A * A) : ℝ) / (STOT : ℝ)
      linarith
    · rw [if_pos hgt]
      let dp := dc.toNat
      have hdc_eq : (dc : ℝ) = (dp : ℝ) := by
        have hZ : dc = (dp : ℤ) := by dsimp only [dp]; omega
        exact_mod_cast hZ
      rw [hdc_eq]
      have hH := H_le_log_mid hA1 hAB
      have hubB := Real.log_le_sub_one_of_pos hrB_pos
      have hlbA := one_sub_inv_le_log hrA_pos
      have hposR : (∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2) ≤ (rB - 1) + (1 / rA - 1) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hposR (show (0 : ℝ) ≤ (dp : ℝ) / (L : ℝ) by positivity)
      have ht1 : (dp : ℝ) / (L : ℝ) * (rB - 1) =
          (((dp : ℤ) * ((2 * Bk + 1 : ℕ) * L - 2 * N) * (STOT : ℤ) : ℤ) : ℝ) /
            ((2 * N * L : ℕ) : ℝ) / (STOT : ℝ) := by
        dsimp only [rB]; push_cast; field_simp [hLR.ne', hNR.ne', (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
      have ht2 : (dp : ℝ) / (L : ℝ) * (1 / rA - 1) =
          (((dp : ℤ) * (4 * N - (2 * A + 1 : ℕ) * L * h1) * (STOT : ℤ) : ℤ) : ℝ) /
            (((2 * A + 1) * L * L * h1 : ℕ) : ℝ) / (STOT : ℝ) := by
        dsimp only [rA]; push_cast
        have h2A : 2 * (A : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hLR.ne', hh1R.ne', hNR.ne', h2A, (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
      have hc1 := div_le_div_of_nonneg_right
        (div_le_cdivZ_div (a := (dp : ℤ) * ((2 * Bk + 1 : ℕ) * L - 2 * N) * (STOT : ℤ))
          (b := 2 * N * L) (by positivity)) (by norm_num [STOT] : (0 : ℝ) ≤ STOT)
      have hc2 := div_le_div_of_nonneg_right
        (div_le_cdivZ_div (a := (dp : ℤ) * (4 * N - (2 * A + 1 : ℕ) * L * h1) * (STOT : ℤ))
          (b := (2 * A + 1) * L * L * h1) (by positivity)) (by norm_num [STOT] : (0 : ℝ) ≤ STOT)
      have hdist : (dp : ℝ) / (L : ℝ) * ((rB - 1) + (1 / rA - 1)) =
          (dp : ℝ) / (L : ℝ) * (rB - 1) + (dp : ℝ) / (L : ℝ) * (1 / rA - 1) := by ring
      rw [Int.cast_add, add_div]
      change (dp : ℝ) / (L : ℝ) * ((∑ j ∈ Ioc A Bk, (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)) ≤
        (cdivZ ((dp : ℤ) * ((2 * Bk + 1 : ℕ) * L - 2 * N) * (STOT : ℤ)) (2 * N * L) : ℝ) / (STOT : ℝ) +
        (cdivZ ((dp : ℤ) * (4 * N - (2 * A + 1 : ℕ) * L * h1) * (STOT : ℤ)) ((2 * A + 1) * L * L * h1) : ℝ) / (STOT : ℝ)
      linarith

lemma concStepErrNeg_sound {N L h1 : ℕ} {dc : ℤ}
    (hL : 0 < L) (hh1 : 2 ≤ h1) (hA : dc ≠ 0 → 1 ≤ 2 * N / (L * h1)) :
    -(((dc : ℝ) / (L : ℝ)) *
      ((∑ j ∈ Ioc (2 * N / (L * h1)) (N / L), (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2))) ≤
      (concStepErrNeg N L h1 dc : ℝ) / (STOT : ℝ) := by
  have h := concStepErrPos_sound (dc := -dc) hL hh1 (fun hne => hA (by omega))
  unfold concStepErrNeg
  set term : ℝ := (∑ j ∈ Ioc (2 * N / (L * h1)) (N / L), (1 : ℝ) / (j : ℝ)) - Real.log ((h1 : ℝ) / 2)
  have heq : ((-dc : ℤ) : ℝ) / (L : ℝ) * term = -((dc : ℝ) / (L : ℝ) * term) := by push_cast; ring
  linarith

-- Main-term integer helpers
def iAvgUBNat (C : PCert) : ℕ :=
  ∑ bi ∈ range (nBOf C.uMax),
    (∑ di ∈ range C.nD, cntOf C.nD di * wInt C bi di) * logUB7 (hiOf C.uMax bi + 1) (loOf bi)

def subMainLBNat (C : PCert) (bSub a : ℕ) : ℕ :=
  ∑ bi ∈ range bSub,
    (∑ di ∈ range C.nD, multCntP C.nD a di * wInt C bi di) * logLB5 (hiOf C.uMax bi + 1) (loOf bi)

lemma iAvgUB_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) :
    ∑ ki ∈ range C.nD, (1 / (divAt ki : ℝ)) *
      ∑ bi ∈ range (nBOf C.uMax),
        ((cTr C (nBOf C.uMax) bi ki - cTr C (nBOf C.uMax) (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) ≤
      (iAvgUBNat C : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ)) := by
  have hrew : ∑ ki ∈ range C.nD, (1 / (divAt ki : ℝ)) *
      ∑ bi ∈ range (nBOf C.uMax),
        ((cTr C (nBOf C.uMax) bi ki - cTr C (nBOf C.uMax) (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) =
      ∑ bi ∈ range (nBOf C.uMax),
        (∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) / (Nat.lcm 1 (divAt ki) : ℝ)) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) := by
    have h1 : ∀ ki ∈ range C.nD,
        (1 / (divAt ki : ℝ)) * ∑ bi ∈ range (nBOf C.uMax),
          ((cTr C (nBOf C.uMax) bi ki - cTr C (nBOf C.uMax) (bi + 1) ki : ℤ) : ℝ) *
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) =
        ∑ bi ∈ range (nBOf C.uMax),
          ((cInt C bi ki : ℝ) / (Nat.lcm 1 (divAt ki) : ℝ)) *
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) := by
      intro ki _; rw [sum_dc_log_eq hu (le_refl _), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro bi _; rw [Nat.lcm_one_left]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro bi _; rw [Finset.sum_mul]
  rw [hrew]; unfold iAvgUBNat; rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum; intro bi hbi
  have hbi_lt : bi < nBOf C.uMax := mem_range.mp hbi
  rw [sum_cInt_div_lcm_eq hD (by omega)]
  have hcnt : ∑ di ∈ range C.nD, (multCntP C.nD 1 di : ℝ) * (wInt C bi di : ℝ) =
      ((∑ di ∈ range C.nD, cntOf C.nD di * wInt C bi di : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro di hdi
    rw [cntOf_eq_multCntP_one hD (mem_range.mp hdi), Nat.cast_mul]
  rw [hcnt]
  have hlo_pos : 0 < loOf bi := by have := loOf_ge_two bi; omega
  have hlt : loOf bi < hiOf C.uMax bi + 1 := by have := loOf_le_hiOf hu hbi_lt; omega
  have hlog := log_div_le_logUB7 hlo_pos hlt
  have hcast_hi : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
  rw [hcast_hi] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ (1 / ((1 : ℝ) * (pOf C.nD : ℝ))) *
      ((∑ di ∈ range C.nD, cntOf C.nD di * wInt C bi di : ℕ) : ℝ) by positivity)
  have heq : (1 / ((1 : ℝ) * (pOf C.nD : ℝ))) *
      ((∑ di ∈ range C.nD, cntOf C.nD di * wInt C bi di : ℕ) : ℝ) *
      ((logUB7 (hiOf C.uMax bi + 1) (loOf bi) : ℝ) / (STOT : ℝ)) =
      (((∑ di ∈ range C.nD, cntOf C.nD di * wInt C bi di) * logUB7 (hiOf C.uMax bi + 1) (loOf bi) : ℕ) : ℝ) /
        ((pOf C.nD : ℝ) * (STOT : ℝ)) := by push_cast; ring
  linarith

lemma subMainLB_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax)
    {bSub a : ℕ} (ha : 1 ≤ a) (hbSub : bSub ≤ nBOf C.uMax) :
    (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) ≤
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub,
          ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) := by
  have hrew : ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
      ∑ bi ∈ range bSub,
        ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) =
      ∑ bi ∈ range bSub,
        (∑ ki ∈ range C.nD, (cInt C bi ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ)) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) := by
    have h1 : ∀ ki ∈ range C.nD,
        (1 / (Nat.lcm a (divAt ki) : ℝ)) * ∑ bi ∈ range bSub,
          ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2) =
        ∑ bi ∈ range bSub,
          ((cInt C bi ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ)) *
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / (loOf bi : ℝ)) := by
      intro ki _; rw [sum_dc_log_eq hu hbSub, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro bi _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro bi _; rw [Finset.sum_mul]
  rw [hrew]; unfold subMainLBNat; rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum; intro bi hbi
  have hbi_lt : bi < nBOf C.uMax := lt_of_lt_of_le (mem_range.mp hbi) hbSub
  rw [sum_cInt_div_lcm_eq hD (by omega)]
  have hlo_pos : 0 < loOf bi := by have := loOf_ge_two bi; omega
  have hlt : loOf bi < hiOf C.uMax bi + 1 := by have := loOf_le_hiOf hu hbi_lt; omega
  have hlog := logLB5_le_log_div hlo_pos hlt
  have hcast_hi : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
  rw [hcast_hi] at hlog
  have hnn : (0 : ℝ) ≤ (1 / ((a : ℝ) * (pOf C.nD : ℝ))) *
      ∑ di ∈ range C.nD, (multCntP C.nD a di : ℝ) * (wInt C bi di : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlog hnn
  have heq : (1 / ((a : ℝ) * (pOf C.nD : ℝ))) *
      (∑ di ∈ range C.nD, (multCntP C.nD a di : ℝ) * (wInt C bi di : ℝ)) *
      ((logLB5 (hiOf C.uMax bi + 1) (loOf bi) : ℝ) / (STOT : ℝ)) =
      (((∑ di ∈ range C.nD, multCntP C.nD a di * wInt C bi di) *
        logLB5 (hiOf C.uMax bi + 1) (loOf bi) : ℕ) : ℝ) / ((a : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
    push_cast; ring
  linarith

-- Engine 2A: Symbolic `a ∤ m` (`M2_1..M2_4`)
def symAllErrNat (C : PCert) (nMin : ℕ) : ℕ :=
  let P := pOf C.nD
  let nB := nBOf C.uMax
  (∑ ki ∈ range C.nD, symTopErr P nMin (divAt ki) (cInt C 0 ki)) +
  ∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
    symStepErrPos P nMin (divAt ki) (hiOf C.uMax bi + 1) (cTr C nB bi ki - cTr C nB (bi + 1) ki)

def symSubErrNat (C : PCert) (nMin bSub a : ℕ) : ℕ :=
  let P := pOf C.nD
  (∑ ki ∈ range C.nD, symTopErr P nMin (Nat.lcm a (divAt ki)) (cInt C 0 ki)) +
  ∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
    symStepErrNeg P nMin (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1) (cTr C bSub bi ki - cTr C bSub (bi + 1) ki)

def symAllAmOk (C : PCert) (nMin : ℕ) : Bool :=
  let nB := nBOf C.uMax
  (List.range C.nD).all fun ki =>
    decide (divAt ki < 2 * nMin) &&
    (List.range nB).all fun bi =>
      let dc := cTr C nB bi ki - cTr C nB (bi + 1) ki
      (dc == 0) || decide (1 ≤ 2 * nMin / (divAt ki * (hiOf C.uMax bi + 1)))

def symSubAmOk (C : PCert) (nMin bSub a : ℕ) : Bool :=
  (List.range C.nD).all fun ki =>
    let L := Nat.lcm a (divAt ki)
    decide (L < 2 * nMin) &&
    (List.range bSub).all fun bi =>
      let dc := cTr C bSub bi ki - cTr C bSub (bi + 1) ki
      (dc == 0) || decide (1 ≤ 2 * nMin / (L * (hiOf C.uMax bi + 1)))

def mod2SymOk (C : PCert) (aMin aMax nMin bSub : ℕ) : Bool :=
  let P := pOf C.nD
  let allUb := iAvgUBNat C + symAllErrNat C nMin
  decide (0 < bSub) && decide (bSub ≤ nBOf C.uMax) &&
  symAllAmOk C nMin &&
  (List.range (aMax - aMin + 1)).all fun idx =>
    let a := aMin + idx
    symSubAmOk C nMin bSub a &&
    decide (a * allUb + P * C.den * STOT + a * symSubErrNat C nMin bSub a ≤
      a * P * C.den * STOT + subMainLBNat C bSub a)

lemma sum_W_all_sym_le {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    {n nMin : ℕ} (hn : nMin ≤ n) (ham : symAllAmOk C nMin = true) :
    ∑ m ∈ Icc 1 n, W C n m ≤
      ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
  let nB := nBOf C.uMax
  let P := pOf C.nD
  have hPpos : 0 < P := pOf_pos
  have hfilt : ∑ m ∈ Icc 1 n, W C n m =
      ∑ m ∈ (Icc 1 n).filter (fun m => 1 ∣ m ∧ 2 * n / m ≤ C.uMax ∧ bandOf (2 * n / m) < nB), W C n m := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot; rw [mem_filter] at hnot; have hmIcc := mem_Icc.mp hm
    have ht2 : 2 ≤ 2 * n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hgt : ¬ 2 * n / m ≤ C.uMax := fun hle => hnot ⟨hm, one_dvd m, hle, bandOf_lt ht2 hle⟩
    unfold W; rw [if_neg (by tauto)]
  rw [hfilt, sum_W_div_eq hD hu (by omega) (le_refl nB)]
  unfold symAllAmOk at ham
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ham
  have hsplit :
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm 1 (divAt ki) : ℝ)) *
        ∑ bi ∈ range nB, ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) *
          ∑ j ∈ Ioc (2 * n / (Nat.lcm 1 (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm 1 (divAt ki)),
            (1 : ℝ) / (j : ℝ) =
      (∑ ki ∈ range C.nD, (1 / (divAt ki : ℝ)) *
        ∑ bi ∈ range nB, ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) +
      (∑ ki ∈ range C.nD, (cInt C 0 ki : ℝ) / (divAt ki : ℝ) *
        (Real.log (((n / divAt ki : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (divAt ki : ℝ)))) +
      (∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
        ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) / (divAt ki : ℝ) *
          ((∑ j ∈ Ioc (2 * n / (divAt ki * (hiOf C.uMax bi + 1))) (n / divAt ki), (1 : ℝ) / (j : ℝ)) -
            (Real.log (((n / divAt ki : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (divAt ki : ℝ))) -
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ki _
    rw [Nat.lcm_one_left]
    have hnb_pos : 0 < nB := by dsimp only [nB, nBOf]; omega
    rw [← sum_dc_eq_c0 C hnb_pos (ki := ki), Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro bi _; ring
  rw [hsplit]
  have h1 := iAvgUB_sound hD hu
  have h2 : ∑ ki ∈ range C.nD, (cInt C 0 ki : ℝ) / (divAt ki : ℝ) *
      (Real.log (((n / divAt ki : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (divAt ki : ℝ))) ≤
      ((∑ ki ∈ range C.nD, symTopErr P nMin (divAt ki) (cInt C 0 ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    exact le_trans (le_abs_self _) (symTopErr_sound hPpos hn divAt_pos (ham ki (mem_range.mp hki)).1)
  have h3 : ∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
      ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) / (divAt ki : ℝ) *
        ((∑ j ∈ Ioc (2 * n / (divAt ki * (hiOf C.uMax bi + 1))) (n / divAt ki), (1 : ℝ) / (j : ℝ)) -
          (Real.log (((n / divAt ki : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (divAt ki : ℝ))) -
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) ≤
      ((∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
        symStepErrPos P nMin (divAt ki) (hiOf C.uMax bi + 1) (cTr C nB bi ki - cTr C nB (bi + 1) ki) : ℕ) : ℝ) /
        ((P : ℝ) * (STOT : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro bi hbi
    have hki_lt := mem_range.mp hki; have hbi_lt := mem_range.mp hbi
    have hh1 : 2 ≤ hiOf C.uMax bi + 1 := by have := loOf_ge_two bi; have := loOf_le_hiOf hu hbi_lt; omega
    have hcast : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact symStepErrPos_sound hPpos hn divAt_pos hh1 (fun hne => by
      rcases (ham ki hki_lt).2 bi hbi_lt with h0 | hge
      · exact absurd h0 hne
      · exact hge)
  have hcomb := add_le_add (add_le_add h1 h2) h3
  have hrhs : (iAvgUBNat C : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ)) +
      ((∑ ki ∈ range C.nD, symTopErr P nMin (divAt ki) (cInt C 0 ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) +
      ((∑ ki ∈ range C.nD, ∑ bi ∈ range nB, symStepErrPos P nMin (divAt ki) (hiOf C.uMax bi + 1)
        (cTr C nB bi ki - cTr C nB (bi + 1) ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) =
      ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) / ((pOf C.nD : ℝ) * (STOT : ℝ)) := by
    unfold symAllErrNat; dsimp only [P, nB]; rw [Nat.cast_add]; ring
  rw [hrhs] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (C.den : ℝ) by positivity)
  have heq : 1 / (C.den : ℝ) * (((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) / ((pOf C.nD : ℝ) * (STOT : ℝ))) =
      ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by ring
  dsimp only [nB] at *
  linarith

lemma sum_W_sub_sym_ge {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    {n nMin bSub a : ℕ} (ha : 1 ≤ a) (hn : nMin ≤ n)
    (hb0 : 0 < bSub) (hbLe : bSub ≤ nBOf C.uMax) (ham : symSubAmOk C nMin bSub a = true) :
    (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
      (symSubErrNat C nMin bSub a : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), W C n m := by
  let P := pOf C.nD
  have hPpos : 0 < P := pOf_pos
  have hsub_le : ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m ∧ 2 * n / m ≤ C.uMax ∧ bandOf (2 * n / m) < bSub), W C n m ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), W C n m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
      (fun m _ _ => W_nonneg C n m)
  rw [sum_W_div_eq hD hu ha hbLe] at hsub_le
  unfold symSubAmOk at ham
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ham
  have hsplit :
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub, ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          ∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm a (divAt ki)),
            (1 : ℝ) / (j : ℝ) =
      (∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub, ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) -
      (∑ ki ∈ range C.nD, -((cInt C 0 ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
        (Real.log (((n / Nat.lcm a (divAt ki) : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (Nat.lcm a (divAt ki) : ℝ))))) -
      (∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
        -(((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
          ((∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm a (divAt ki)), (1 : ℝ) / (j : ℝ)) -
            (Real.log (((n / Nat.lcm a (divAt ki) : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (Nat.lcm a (divAt ki) : ℝ))) -
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ki _
    rw [← sum_dc_eq_c0 C hb0 (ki := ki), Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro bi _; ring
  have h1 := subMainLB_sound hD hu ha hbLe
  have h2 : ∑ ki ∈ range C.nD, -((cInt C 0 ki : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
      (Real.log (((n / Nat.lcm a (divAt ki) : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (Nat.lcm a (divAt ki) : ℝ)))) ≤
      ((∑ ki ∈ range C.nD, symTopErr P nMin (Nat.lcm a (divAt ki)) (cInt C 0 ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    exact le_trans (neg_le_abs _) (symTopErr_sound hPpos hn (Nat.lcm_pos (by omega) divAt_pos) (ham ki (mem_range.mp hki)).1)
  have h3 : ∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
      -(((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
        ((∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm a (divAt ki)), (1 : ℝ) / (j : ℝ)) -
          (Real.log (((n / Nat.lcm a (divAt ki) : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) / (Nat.lcm a (divAt ki) : ℝ))) -
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2))) ≤
      ((∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
        symStepErrNeg P nMin (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1)
          (cTr C bSub bi ki - cTr C bSub (bi + 1) ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    rw [Nat.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro bi hbi
    have hki_lt := mem_range.mp hki; have hbi_lt := lt_of_lt_of_le (mem_range.mp hbi) hbLe
    have hh1 : 2 ≤ hiOf C.uMax bi + 1 := by have := loOf_ge_two bi; have := loOf_le_hiOf hu hbi_lt; omega
    have hcast : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact symStepErrNeg_sound hPpos hn (Nat.lcm_pos (by omega) divAt_pos) hh1 (fun hne => by
      rcases (ham ki hki_lt).2 bi (mem_range.mp hbi) with h0 | hge
      · exact absurd h0 hne
      · exact hge)
  have hsub_eq : (symSubErrNat C nMin bSub a : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ)) =
      ((∑ ki ∈ range C.nD, symTopErr P nMin (Nat.lcm a (divAt ki)) (cInt C 0 ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) +
      ((∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
        symStepErrNeg P nMin (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1)
          (cTr C bSub bi ki - cTr C bSub (bi + 1) ki) : ℕ) : ℝ) / ((P : ℝ) * (STOT : ℝ)) := by
    unfold symSubErrNat; dsimp only [P]; rw [Nat.cast_add, add_div]
  have hinner : (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
      (symSubErrNat C nMin bSub a : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ)) ≤
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub, ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          ∑ j ∈ Ioc (2 * n / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (n / Nat.lcm a (divAt ki)),
            (1 : ℝ) / (j : ℝ) := by
    rw [hsplit, hsub_eq]; linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ 1 / (C.den : ℝ) by positivity)
  have heq : 1 / (C.den : ℝ) *
      ((subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
        (symSubErrNat C nMin bSub a : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ))) =
      (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
        (symSubErrNat C nMin bSub a : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by ring
  linarith

lemma small_a_to_W_diff {C : PCert} (hD : ValidND C.nD) (hden : 0 < C.den) (hcov : CovProp C)
    {n a : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) (haA : a ∈ A) (ha_u : 2 * a - 1 ≤ C.uMax) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤
      (1 : ℝ) / (a : ℝ) + (∑ m ∈ Icc 1 n, W C n m) - ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), W C n m := by
  have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 haA)).1
  have hsplitA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) = (1 : ℝ) / (a : ℝ) + ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) := by
    rw [← Finset.add_sum_erase A _ haA]
  have hsub_not_dvd : ∀ b ∈ A.erase a, multsOf n b ⊆ (Icc 1 n).filter (fun m => ¬ a ∣ m) := by
    intro b hb m hm; rw [mem_erase] at hb; rw [multsOf, mem_image] at hm
    obtain ⟨j, hj, rfl⟩ := hm; rw [mem_Icc] at hj
    have hbIcc := mem_Icc.mp (hA.1 hb.2)
    have hpos : 0 < j * b := Nat.mul_pos (by omega) hbIcc.1
    have hle : j * b ≤ n := le_trans (Nat.mul_le_mul_right b hj.2) (Nat.div_mul_le_self n b)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, fun hadvd => ?_⟩
    have hdvd : Nat.lcm a b ∣ j * b := Nat.lcm_dvd hadvd (dvd_mul_left b j)
    have := Nat.le_of_dvd hpos hdvd; have := hA.2 haA hb.2 (Ne.symm hb.1); omega
  have hdisj : ((A.erase a : Finset ℕ) : Set ℕ).PairwiseDisjoint (multsOf n) :=
    multsOf_disj (fun b hb => (mem_Icc.mp (hA.1 (mem_erase.mp hb).2)).1)
      (fun x hx y hy hxy => hA.2 (mem_erase.mp hx).2 (mem_erase.mp hy).2 hxy)
  have hcov_er : ∀ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ multsOf n b, W C n m := by
    intro b hb; rw [mem_erase] at hb
    have hbIcc := mem_Icc.mp (hA.1 hb.2)
    have hlcm := hA.2 haA hb.2 (Ne.symm hb.1)
    have hab : n < a * b := lt_of_lt_of_le hlcm (Nat.le_of_dvd (Nat.mul_pos (by omega) hbIcc.1)
      (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)))
    have huMax : 2 * n / b ≤ C.uMax := by
      have h1 : 2 * n / b < 2 * a := (Nat.div_lt_iff_lt_mul hbIcc.1).mpr (by nlinarith); omega
    exact cov_main_le hD hden hcov hbIcc.1 hbIcc.2 huMax
  have herase_le : ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ) ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => ¬ a ∣ m), W C n m := by
    calc ∑ b ∈ A.erase a, (1 : ℝ) / (b : ℝ)
        ≤ ∑ b ∈ A.erase a, ∑ m ∈ multsOf n b, W C n m := Finset.sum_le_sum hcov_er
      _ = ∑ m ∈ (A.erase a).biUnion (multsOf n), W C n m := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => ¬ a ∣ m), W C n m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub_not_dvd) (fun m _ _ => W_nonneg C n m)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun m => a ∣ m) (W C n)).symm
  linarith

lemma mod2_symbolic_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    (hcov : CovProp C) {aMin aMax nMin bSub : ℕ} (haMin1 : 1 ≤ aMin) (haU : 2 * aMax - 1 ≤ C.uMax)
    (hok : mod2SymOk C aMin aMax nMin bSub = true) :
    ∀ (n : ℕ) (A : Finset ℕ), nMin ≤ n → Erdos542.IsLcmFree n A →
      (∃ a ∈ A, aMin ≤ a ∧ a ≤ aMax) → ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ 1 := by
  unfold mod2SymOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨hb0, hbLe⟩, hamAll⟩, haLoop⟩ := hok
  intro n A hn hA ⟨a, haA, haLo, haHi⟩
  have ha_ok := haLoop (a - aMin) (by omega)
  rw [show aMin + (a - aMin) = a by omega] at ha_ok
  obtain ⟨hamSub, hineq⟩ := ha_ok
  have hdiff := small_a_to_W_diff hD hden hcov hA haA (by omega)
  have hall := sum_W_all_sym_le hD hu hden hn hamAll
  have hsub := sum_W_sub_sym_ge hD hu hden (by omega : 1 ≤ a) hn hb0 hbLe hamSub
  let P := pOf C.nD
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (pOf_pos (nD := C.nD))
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
  have hstotR : (0 : ℝ) < STOT := by norm_num [STOT]
  have hineqR : (a : ℝ) * ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) +
      (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (a : ℝ) * (symSubErrNat C nMin bSub a : ℝ) ≤
      (a : ℝ) * (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (subMainLBNat C bSub a : ℝ) := by exact_mod_cast hineq
  have hdiv := div_le_div_of_nonneg_right hineqR (show (0 : ℝ) ≤ (a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ) by positivity)
  have hlhs : ((a : ℝ) * ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) +
      (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (a : ℝ) * (symSubErrNat C nMin bSub a : ℝ)) /
      ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) =
      (1 : ℝ) / (a : ℝ) + ((iAvgUBNat C : ℝ) + (symAllErrNat C nMin : ℝ)) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) +
        (symSubErrNat C nMin bSub a : ℝ) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) := by
    field_simp [haR.ne', hdenR.ne', hPpos.ne', hstotR.ne']; ring
  have hrhs : ((a : ℝ) * (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (subMainLBNat C bSub a : ℝ)) /
      ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) =
      1 + (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) := by
    field_simp [haR.ne', hdenR.ne', hPpos.ne', hstotR.ne']
  linarith

-- Concrete quadratic-cancellation sum bounds (precomputed sparse `dcList` once per chunk!)

end OMA.Finite542Modular
