import Core4

open Finset
namespace OMA.Finite542Modular
def buildDcList (C : PCert) (bLim a : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range C.nD).flatMap fun ki =>
    let L := Nat.lcm a (divAt ki)
    (List.range bLim).filterMap fun bi =>
      let dc := cTr C bLim bi ki - cTr C bLim (bi + 1) ki
      if dc == 0 then none else some (L, hiOf C.uMax bi + 1, dc)

def concAllErrZFrom (dcs : List (ℕ × ℕ × ℤ)) (N : ℕ) : ℤ :=
  dcs.foldl (fun acc t => acc + concStepErrPos N t.1 t.2.1 t.2.2) 0

def concSubErrZFrom (dcs : List (ℕ × ℕ × ℤ)) (N : ℕ) : ℤ :=
  dcs.foldl (fun acc t => acc + concStepErrNeg N t.1 t.2.1 t.2.2) 0

def concAOkFrom (dcs : List (ℕ × ℕ × ℤ)) (N : ℕ) : Bool :=
  dcs.all fun t => decide (1 ≤ 2 * N / (t.1 * t.2.1))

def concAllErrZ (C : PCert) (N : ℕ) : ℤ :=
  concAllErrZFrom (buildDcList C (nBOf C.uMax) 1) N

def concSubErrZ (C : PCert) (bSub N a : ℕ) : ℤ :=
  concSubErrZFrom (buildDcList C bSub a) N

def concAllAOk (C : PCert) (N : ℕ) : Bool :=
  concAOkFrom (buildDcList C (nBOf C.uMax) 1) N

def concSubAOk (C : PCert) (bSub N a : ℕ) : Bool :=
  concAOkFrom (buildDcList C bSub a) N

lemma range_foldl_int_eq_sum (m : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range m).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ range m, f i := by
  induction m generalizing init with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]; omega

lemma list_foldl_add_flatMap {α β : Type} (l : List α) (g : α → List β) (h : β → ℤ) (init : ℤ) :
    (l.flatMap g).foldl (fun acc y => acc + h y) init =
      l.foldl (fun acc x => (g x).foldl (fun a y => a + h y) acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.foldl_append, ih]

lemma list_foldl_add_filterMap {α β : Type} (l : List α) (g : α → Option β) (h : β → ℤ) (init : ℤ) :
    (l.filterMap g).foldl (fun acc y => acc + h y) init =
      l.foldl (fun acc x => match g x with | none => acc | some y => acc + h y) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => cases hgx : g x <;> simp [hgx, ih]

lemma list_foldl_congr {α β : Type} {f1 f2 : β → α → β} (h : ∀ b a, f1 b a = f2 b a)
    (init : β) (l : List α) : l.foldl f1 init = l.foldl f2 init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h, ih]

lemma buildDcList_foldl_eq (C : PCert) (bLim a : ℕ) (f : ℕ → ℕ → ℤ → ℤ)
    (hf0 : ∀ L h1, f L h1 0 = 0) (init : ℤ) :
    (buildDcList C bLim a).foldl (fun acc t => acc + f t.1 t.2.1 t.2.2) init =
      init + ∑ ki ∈ range C.nD, ∑ bi ∈ range bLim,
        f (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1) (cTr C bLim bi ki - cTr C bLim (bi + 1) ki) := by
  unfold buildDcList
  rw [list_foldl_add_flatMap (h := fun (t : ℕ × ℕ × ℤ) => f t.1 t.2.1 t.2.2)]
  rw [list_foldl_congr (f2 := fun acc ki => acc + ∑ bi ∈ range bLim,
    f (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1) (cTr C bLim bi ki - cTr C bLim (bi + 1) ki))]
  · exact range_foldl_int_eq_sum C.nD _ init
  · intro acc ki
    rw [list_foldl_add_filterMap (h := fun (t : ℕ × ℕ × ℤ) => f t.1 t.2.1 t.2.2)]
    rw [list_foldl_congr (f2 := fun a0 bi => a0 +
      f (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1) (cTr C bLim bi ki - cTr C bLim (bi + 1) ki))]
    · exact range_foldl_int_eq_sum bLim _ acc
    · intro a0 bi
      by_cases h0 : cTr C bLim bi ki - cTr C bLim (bi + 1) ki = 0
      · simp [h0, hf0]
      · simp [h0]

lemma buildDcList_all_sound {C : PCert} {bLim a N : ℕ}
    (h : concAOkFrom (buildDcList C bLim a) N = true) :
    ∀ ki < C.nD, ∀ bi < bLim,
      cTr C bLim bi ki - cTr C bLim (bi + 1) ki ≠ 0 →
        1 ≤ 2 * N / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1)) := by
  intro ki hki bi hbi hne
  unfold concAOkFrom at h
  rw [List.all_eq_true] at h
  have hmem : (Nat.lcm a (divAt ki), hiOf C.uMax bi + 1, cTr C bLim bi ki - cTr C bLim (bi + 1) ki) ∈
      buildDcList C bLim a := by
    unfold buildDcList
    rw [List.mem_flatMap]
    refine ⟨ki, List.mem_range.mpr hki, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨bi, List.mem_range.mpr hbi, ?_⟩
    have hbeq : (cTr C bLim bi ki - cTr C bLim (bi + 1) ki == 0) = false := by simp [hne]
    simp [hbeq]
  exact of_decide_eq_true (h _ hmem)

lemma concAllErrZ_eq_sum (C : PCert) (N : ℕ) :
    concAllErrZ C N =
      ∑ ki ∈ range C.nD, ∑ bi ∈ range (nBOf C.uMax),
        concStepErrPos N (divAt ki) (hiOf C.uMax bi + 1)
          (cTr C (nBOf C.uMax) bi ki - cTr C (nBOf C.uMax) (bi + 1) ki) := by
  unfold concAllErrZ concAllErrZFrom
  rw [buildDcList_foldl_eq C (nBOf C.uMax) 1 (concStepErrPos N) (fun _ _ => by simp [concStepErrPos]), zero_add]
  apply Finset.sum_congr rfl; intro ki _; rw [Nat.lcm_one_left]

lemma concSubErrZ_eq_sum (C : PCert) (bSub N a : ℕ) :
    concSubErrZ C bSub N a =
      ∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
        concStepErrNeg N (Nat.lcm a (divAt ki)) (hiOf C.uMax bi + 1)
          (cTr C bSub bi ki - cTr C bSub (bi + 1) ki) := by
  unfold concSubErrZ concSubErrZFrom
  rw [buildDcList_foldl_eq C bSub a (concStepErrNeg N) (fun _ _ => by simp [concStepErrNeg, concStepErrPos]), zero_add]

lemma sum_W_all_conc_le {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    {N : ℕ} (hAok : concAllAOk C N = true) :
    ∑ m ∈ Icc 1 N, W C N m ≤
      ((iAvgUBNat C : ℝ) + (pOf C.nD : ℝ) * (concAllErrZ C N : ℝ)) /
        ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
  let nB := nBOf C.uMax; let P := pOf C.nD
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (pOf_pos (nD := C.nD))
  have hfilt : ∑ m ∈ Icc 1 N, W C N m =
      ∑ m ∈ (Icc 1 N).filter (fun m => 1 ∣ m ∧ 2 * N / m ≤ C.uMax ∧ bandOf (2 * N / m) < nB), W C N m := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot; rw [mem_filter] at hnot; have hmIcc := mem_Icc.mp hm
    have ht2 : 2 ≤ 2 * N / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hgt : ¬ 2 * N / m ≤ C.uMax := fun hle => hnot ⟨hm, one_dvd m, hle, bandOf_lt ht2 hle⟩
    unfold W; rw [if_neg (by tauto)]
  rw [hfilt, sum_W_div_eq hD hu (by omega) (le_refl nB)]
  have hAall := buildDcList_all_sound hAok
  have hsplit :
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm 1 (divAt ki) : ℝ)) *
        ∑ bi ∈ range nB, ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) *
          ∑ j ∈ Ioc (2 * N / (Nat.lcm 1 (divAt ki) * (hiOf C.uMax bi + 1))) (N / Nat.lcm 1 (divAt ki)),
            (1 : ℝ) / (j : ℝ) =
      (∑ ki ∈ range C.nD, (1 / (divAt ki : ℝ)) *
        ∑ bi ∈ range nB, ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) +
      (∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
        ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) / (divAt ki : ℝ) *
          ((∑ j ∈ Ioc (2 * N / (divAt ki * (hiOf C.uMax bi + 1))) (N / divAt ki), (1 : ℝ) / (j : ℝ)) -
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ki _
    rw [Nat.lcm_one_left, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro bi _; ring
  rw [hsplit]
  have h1 := iAvgUB_sound hD hu
  have h2 : ∑ ki ∈ range C.nD, ∑ bi ∈ range nB,
      ((cTr C nB bi ki - cTr C nB (bi + 1) ki : ℤ) : ℝ) / (divAt ki : ℝ) *
        ((∑ j ∈ Ioc (2 * N / (divAt ki * (hiOf C.uMax bi + 1))) (N / divAt ki), (1 : ℝ) / (j : ℝ)) -
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) ≤
      (concAllErrZ C N : ℝ) / (STOT : ℝ) := by
    rw [concAllErrZ_eq_sum, Int.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    rw [Int.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro bi hbi
    have hbi_lt := mem_range.mp hbi
    have hh1 : 2 ≤ hiOf C.uMax bi + 1 := by have := loOf_ge_two bi; have := loOf_le_hiOf hu hbi_lt; omega
    have hcast : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact concStepErrPos_sound divAt_pos hh1 (fun hne => by
      have := hAall ki (mem_range.mp hki) bi hbi_lt hne
      rwa [Nat.lcm_one_left] at this)
  have hcomb := add_le_add h1 h2
  have hrhs : (iAvgUBNat C : ℝ) / ((pOf C.nD : ℝ) * (STOT : ℝ)) + (concAllErrZ C N : ℝ) / (STOT : ℝ) =
      ((iAvgUBNat C : ℝ) + (pOf C.nD : ℝ) * (concAllErrZ C N : ℝ)) / ((pOf C.nD : ℝ) * (STOT : ℝ)) := by
    dsimp only [P] at hPpos
    field_simp [hPpos.ne', (show (STOT : ℝ) ≠ 0 by norm_num [STOT])]
  rw [hrhs] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (C.den : ℝ) by positivity)
  have heq : 1 / (C.den : ℝ) *
      (((iAvgUBNat C : ℝ) + (pOf C.nD : ℝ) * (concAllErrZ C N : ℝ)) / ((pOf C.nD : ℝ) * (STOT : ℝ))) =
      ((iAvgUBNat C : ℝ) + (pOf C.nD : ℝ) * (concAllErrZ C N : ℝ)) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by ring
  dsimp only [nB] at *
  linarith

lemma sum_W_sub_conc_ge {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    {bSub N a : ℕ} (ha : 1 ≤ a) (hbLe : bSub ≤ nBOf C.uMax) (hAok : concSubAOk C bSub N a = true) :
    (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
      (concSubErrZ C bSub N a : ℝ) / ((C.den : ℝ) * (STOT : ℝ)) ≤
      ∑ m ∈ (Icc 1 N).filter (fun m => a ∣ m), W C N m := by
  have hsub_le : ∑ m ∈ (Icc 1 N).filter (fun m => a ∣ m ∧ 2 * N / m ≤ C.uMax ∧ bandOf (2 * N / m) < bSub), W C N m ≤
      ∑ m ∈ (Icc 1 N).filter (fun m => a ∣ m), W C N m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rw [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
      (fun m _ _ => W_nonneg C N m)
  rw [sum_W_div_eq hD hu ha hbLe] at hsub_le
  have hAall := buildDcList_all_sound hAok
  have hsplit :
      ∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub, ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          ∑ j ∈ Ioc (2 * N / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (N / Nat.lcm a (divAt ki)),
            (1 : ℝ) / (j : ℝ) =
      (∑ ki ∈ range C.nD, (1 / (Nat.lcm a (divAt ki) : ℝ)) *
        ∑ bi ∈ range bSub, ((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) *
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)) -
      (∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
        -(((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
          ((∑ j ∈ Ioc (2 * N / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (N / Nat.lcm a (divAt ki)), (1 : ℝ) / (j : ℝ)) -
            Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ki _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro bi _; ring
  have h1 := subMainLB_sound hD hu ha hbLe
  have h2 : ∑ ki ∈ range C.nD, ∑ bi ∈ range bSub,
      -(((cTr C bSub bi ki - cTr C bSub (bi + 1) ki : ℤ) : ℝ) / (Nat.lcm a (divAt ki) : ℝ) *
        ((∑ j ∈ Ioc (2 * N / (Nat.lcm a (divAt ki) * (hiOf C.uMax bi + 1))) (N / Nat.lcm a (divAt ki)), (1 : ℝ) / (j : ℝ)) -
          Real.log (((hiOf C.uMax bi : ℝ) + 1) / 2))) ≤
      (concSubErrZ C bSub N a : ℝ) / (STOT : ℝ) := by
    rw [concSubErrZ_eq_sum, Int.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro ki hki
    rw [Int.cast_sum, Finset.sum_div]; apply Finset.sum_le_sum; intro bi hbi
    have hbi_lt := lt_of_lt_of_le (mem_range.mp hbi) hbLe
    have hh1 : 2 ≤ hiOf C.uMax bi + 1 := by have := loOf_ge_two bi; have := loOf_le_hiOf hu hbi_lt; omega
    have hcast : ((hiOf C.uMax bi + 1 : ℕ) : ℝ) = (hiOf C.uMax bi : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact concStepErrNeg_sound (Nat.lcm_pos (by omega) divAt_pos) hh1 (fun hne => hAall ki (mem_range.mp hki) bi (mem_range.mp hbi) hne)
  have hcomb := sub_le_sub h1 h2
  rw [← hsplit] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (C.den : ℝ) by positivity)
  have heq : 1 / (C.den : ℝ) * ((subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
      (concSubErrZ C bSub N a : ℝ) / (STOT : ℝ)) =
      (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) -
        (concSubErrZ C bSub N a : ℝ) / ((C.den : ℝ) * (STOT : ℝ)) := by ring
  linarith

-- Engine 2B: Concrete-anchor `a ∤ m` (`M2_0`: `1008 ≤ n ≤ 5500`, `2 ≤ a ≤ 28`)
def mod2ConcAnchorOkFast (C : PCert) (iUb N d : ℕ)
    (dcsAll : List (ℕ × ℕ × ℤ)) (subItems : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))) : Bool :=
  let P := pOf C.nD
  let eAll := concAllErrZFrom dcsAll N
  let tailUb := ceilDiv (2 * d * STOT) (2 * N + 1)
  concAOkFrom dcsAll N &&
  subItems.all fun (subLb, a, dcsSub) =>
    concAOkFrom dcsSub N &&
    decide ((a : ℤ) * ((iUb : ℤ) + (P : ℤ) * eAll + (P : ℤ) * concSubErrZFrom dcsSub N +
              (P * C.den * tailUb : ℤ)) + (P * C.den * STOT : ℤ) ≤
            (a * P * C.den * STOT : ℤ) + (subLb : ℤ))

def mod2ConcChainLoopGo (C : PCert) (iUb : ℕ)
    (dcsAll : List (ℕ × ℕ × ℤ)) (subItems : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))) :
    ℕ → ℕ → ℕ → ℕ × Bool
  | 0, cur, _ => (cur, true)
  | k + 1, cur, s =>
    let d := s &&& 1023
    if mod2ConcAnchorOkFast C iUb cur d dcsAll subItems then
      mod2ConcChainLoopGo C iUb dcsAll subItems k (cur + d + 1) (s >>> 10)
    else (cur, false)

def mod2ConcChainLoop (C : PCert) (iUb bSub aMin : ℕ) (subLbs : List ℕ) (k cur s : ℕ) : ℕ × Bool :=
  let dcsAll := buildDcList C (nBOf C.uMax) 1
  let subItems := (subLbs.zipIdx aMin).map fun (subLb, a) => (subLb, a, buildDcList C bSub a)
  mod2ConcChainLoopGo C iUb dcsAll subItems k cur s

lemma mod2_conc_anchor_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    (hcov : CovProp C) {iUb bSub aMin aMax N d n : ℕ} {A : Finset ℕ} {subLbs : List ℕ}
    (hiUb : iAvgUBNat C = iUb) (haMaxN : aMax ≤ N) (hlo : N ≤ n) (hhi : n ≤ N + d)
    (hbLe : bSub ≤ nBOf C.uMax) (haMin1 : 1 ≤ aMin) (haU : 2 * aMax - 1 ≤ C.uMax)
    (hA : Erdos542.IsLcmFree n A) (hex : ∃ a ∈ A, aMin ≤ a ∧ a ≤ aMax)
    (hsub_ok : ∀ a, aMin ≤ a → a ≤ aMax → (subMainLBNat C bSub a, a) ∈ subLbs.zipIdx aMin)
    (hok : mod2ConcAnchorOkFast C iUb N d (buildDcList C (nBOf C.uMax) 1)
      ((subLbs.zipIdx aMin).map fun (subLb, a) => (subLb, a, buildDcList C bSub a)) = true) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ 1 := by
  subst hiUb
  obtain ⟨a, haA, haLo, haHi⟩ := hex
  have hN1 : 1 ≤ N := by omega
  unfold mod2ConcAnchorOkFast at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hAllOk, hLoop⟩ := hok
  have hmem_sub : (subMainLBNat C bSub a, a, buildDcList C bSub a) ∈
      (subLbs.zipIdx aMin).map fun (subLb, a) => (subLb, a, buildDcList C bSub a) :=
    List.mem_map.mpr ⟨(subMainLBNat C bSub a, a), hsub_ok a haLo haHi, rfl⟩
  obtain ⟨hSubOk, hineq⟩ := hLoop _ hmem_sub
  have hsplit := anchor_split (N := N) (N' := N + d) hA hhi
  have htail1 := tail_harm_le hN1 (by omega : N ≤ N + d)
  rw [Nat.add_sub_cancel_left] at htail1
  have htail2 : 2 * (d : ℝ) / (2 * (N : ℝ) + 1) ≤ (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ) / (STOT : ℝ) := by
    rw [le_div_iff₀ (by norm_num [STOT] : (0 : ℝ) < STOT)]
    have hceil := div_le_ceilDiv (p := 2 * d * STOT) (q := 2 * N + 1) (by omega)
    have : 2 * (d : ℝ) / (2 * (N : ℝ) + 1) * (STOT : ℝ) = ((2 * d * STOT : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact hceil
  have hA' := lcmFree_filter_le hA hlo
  have haA' : a ∈ A.filter (· ≤ N) := mem_filter.mpr ⟨haA, le_trans haHi haMaxN⟩
  have hdiff := small_a_to_W_diff hD hden hcov hA' haA' (by omega)
  have hall := sum_W_all_conc_le hD hu hden hAllOk
  have hsub := sum_W_sub_conc_ge hD hu hden (by omega : 1 ≤ a) hbLe hSubOk
  let P := pOf C.nD
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (pOf_pos (nD := C.nD))
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
  have hstotR : (0 : ℝ) < STOT := by norm_num [STOT]
  have hineqR : (a : ℝ) * ((iAvgUBNat C : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ) +
      (P : ℝ) * (concSubErrZ C bSub N a : ℝ) +
      (P : ℝ) * (C.den : ℝ) * (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ)) +
      (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) ≤
      (a : ℝ) * (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (subMainLBNat C bSub a : ℝ) := by exact_mod_cast hineq
  have hdiv := div_le_div_of_nonneg_right hineqR (show (0 : ℝ) ≤ (a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ) by positivity)
  have hlhs : ((a : ℝ) * ((iAvgUBNat C : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ) +
      (P : ℝ) * (concSubErrZ C bSub N a : ℝ) +
      (P : ℝ) * (C.den : ℝ) * (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ)) +
      (P : ℝ) * (C.den : ℝ) * (STOT : ℝ)) / ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) =
      (1 : ℝ) / (a : ℝ) + ((iAvgUBNat C : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ)) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) +
        (concSubErrZ C bSub N a : ℝ) / ((C.den : ℝ) * (STOT : ℝ)) +
        (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ) / (STOT : ℝ) := by
    field_simp [haR.ne', hdenR.ne', hPpos.ne', hstotR.ne']; ring
  have hrhs : ((a : ℝ) * (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) + (subMainLBNat C bSub a : ℝ)) /
      ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) =
      1 + (subMainLBNat C bSub a : ℝ) / ((a : ℝ) * (C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) := by
    field_simp [haR.ne', hdenR.ne', hPpos.ne', hstotR.ne']
  linarith

lemma mod2_conc_chain_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    (hcov : CovProp C) {iUb bSub aMin aMax k lo hi s n : ℕ} {A : Finset ℕ} {subLbs : List ℕ}
    (hiUb : iAvgUBNat C = iUb) (hlo1 : aMax ≤ lo) (hlo : lo ≤ n) (hhi : n < hi)
    (hbLe : bSub ≤ nBOf C.uMax) (haMin1 : 1 ≤ aMin) (haU : 2 * aMax - 1 ≤ C.uMax)
    (hA : Erdos542.IsLcmFree n A) (hex : ∃ a ∈ A, aMin ≤ a ∧ a ≤ aMax)
    (hsub_ok : ∀ a, aMin ≤ a → a ≤ aMax → (subMainLBNat C bSub a, a) ∈ subLbs.zipIdx aMin)
    (hres : mod2ConcChainLoop C iUb bSub aMin subLbs k lo s = (hi, true)) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ 1 := by
  unfold mod2ConcChainLoop at hres
  dsimp only at hres
  induction k generalizing lo s with
  | zero => simp only [mod2ConcChainLoopGo, Prod.mk.injEq, and_true] at hres; omega
  | succ m ih =>
    simp only [mod2ConcChainLoopGo] at hres
    split_ifs at hres with hok
    · by_cases hle : n ≤ lo + (s &&& 1023)
      · exact mod2_conc_anchor_sound hD hu hden hcov hiUb hlo1 hlo hle hbLe haMin1 haU hA hex hsub_ok hok
      · exact ih (by omega) (by omega) hres
    · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at hres

-- ============================================================================
-- Section 6: Engine 3 — Large-`a` Concrete-Anchor (`M3_1..M3_6`)
-- ============================================================================

def mod3AnchorOkFast (C : PCert) (iUb ovNum : ℕ) (dcs : List (ℕ × ℕ × ℤ)) (N d : ℕ) : Bool :=
  let P := pOf C.nD
  let eN := concAllErrZFrom dcs N
  let tailUb := ceilDiv (2 * d * STOT) (2 * N + 1)
  concAOkFrom dcs N &&
  decide ((iUb : ℤ) + (ovNum : ℤ) + (P : ℤ) * eN + (P * C.den * tailUb : ℤ) ≤ (P * C.den * STOT : ℤ))

def mod3ChainLoopGo (C : PCert) (iUb ovNum : ℕ) (dcs : List (ℕ × ℕ × ℤ)) :
    ℕ → ℕ → ℕ → ℕ × Bool
  | 0, cur, _ => (cur, true)
  | k + 1, cur, s =>
    let d := s &&& 1023
    if mod3AnchorOkFast C iUb ovNum dcs cur d then
      mod3ChainLoopGo C iUb ovNum dcs k (cur + d + 1) (s >>> 10)
    else (cur, false)

def mod3ChainLoop (C : PCert) (iUb ovNum k cur s : ℕ) : ℕ × Bool :=
  mod3ChainLoopGo C iUb ovNum (buildDcList C (nBOf C.uMax) 1) k cur s

lemma mod3_anchor_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    (hcov : CovProp C) {iUb ovNum aMin NMax N d n : ℕ} {A : Finset ℕ}
    (hiUb : iAvgUBNat C = iUb) (haMin1 : 1 ≤ aMin) (hN1 : 1 ≤ N) (hNMax : N ≤ NMax)
    (hsq : 4 * NMax ≤ (C.uMax + 1) * (C.uMax + 1)) (hsw_ov : 2 * NMax / aMin ≤ C.uSwHi)
    (hov_def : (C.den * SINV - C.minCovOv : ℕ) * pOf C.nD * STOT ≤ ovNum * aMin * SINV)
    (hmin_le : C.minCovOv ≤ C.den * SINV) (hlo : N ≤ n) (hhi : n ≤ N + d)
    (hA : Erdos542.IsLcmFree n A) (hA_min : ∀ a ∈ A, aMin ≤ a)
    (hok : mod3AnchorOkFast C iUb ovNum (buildDcList C (nBOf C.uMax) 1) N d = true) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  subst hiUb
  unfold mod3AnchorOkFast at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hAllOk, hineq⟩ := hok
  have hsplit := anchor_split (N := N) (N' := N + d) hA hhi
  have htail1 := tail_harm_le hN1 (by omega : N ≤ N + d)
  rw [Nat.add_sub_cancel_left] at htail1
  have htail2 : 2 * (d : ℝ) / (2 * (N : ℝ) + 1) ≤ (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ) / (STOT : ℝ) := by
    rw [le_div_iff₀ (by norm_num [STOT] : (0 : ℝ) < STOT)]
    have hceil := div_le_ceilDiv (p := 2 * d * STOT) (q := 2 * N + 1) (by omega)
    have : 2 * (d : ℝ) / (2 * (N : ℝ) + 1) * (STOT : ℝ) = ((2 * d * STOT : ℕ) : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact hceil
  let A' := A.filter (· ≤ N)
  have hA' := lcmFree_filter_le hA hlo
  have hA'_min : ∀ a ∈ A', aMin ≤ a := fun a ha => hA_min a (mem_filter.mp ha).1
  have hdisj : (A' : Set ℕ).PairwiseDisjoint (multsOf N) :=
    multsOf_disj (fun a ha => (mem_Icc.mp (hA'.1 ha)).1) hA'.2
  have hbi_sub : A'.biUnion (multsOf N) ⊆ Icc 1 N :=
    Finset.biUnion_subset.mpr (fun a ha => multsOf_sub (mem_Icc.mp (hA'.1 ha)).1)
  have hW_sum : ∑ a ∈ A', ∑ m ∈ multsOf N a, W C N m ≤ ∑ m ∈ Icc 1 N, W C N m := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun m _ _ => W_nonneg C N m)
  have hA'_bound : ∑ a ∈ A', (1 : ℝ) / (a : ℝ) ≤
      (∑ m ∈ Icc 1 N, W C N m) + (ovNum : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
    by_cases hov : ∃ a0 ∈ A', C.uMax < 2 * N / a0
    · obtain ⟨a0, ha0, hu0⟩ := hov
      have ha0_Icc := mem_Icc.mp (hA'.1 ha0)
      have ha0_min : aMin ≤ a0 := hA'_min a0 ha0
      have ha0_hi : 2 * N / a0 ≤ C.uSwHi := by
        have h1 : 2 * N / a0 ≤ 2 * NMax / a0 := Nat.div_le_div_right (by omega)
        have h2 : 2 * NMax / a0 ≤ 2 * NMax / aMin := Nat.div_le_div_left ha0_min (by omega)
        omega
      have herase_u : ∀ b ∈ A'.erase a0, 2 * N / b ≤ C.uMax := by
        intro b hb; rw [mem_erase] at hb; by_contra hgt; push Not at hgt
        have hb_Icc := mem_Icc.mp (hA'.1 hb.2)
        have hm0 : (C.uMax + 1) * a0 ≤ 2 * N := (Nat.le_div_iff_mul_le ha0_Icc.1).mp (by omega)
        have hmb : (C.uMax + 1) * b ≤ 2 * N := (Nat.le_div_iff_mul_le hb_Icc.1).mp (by omega)
        have hprod : (C.uMax + 1) * (C.uMax + 1) * (a0 * b) ≤ 4 * N * N := by
          calc (C.uMax + 1) * (C.uMax + 1) * (a0 * b)
              = ((C.uMax + 1) * a0) * ((C.uMax + 1) * b) := by ring
            _ ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hm0 hmb
            _ = 4 * N * N := by ring
        have h4NN : 4 * N * N ≤ (C.uMax + 1) * (C.uMax + 1) * N := by
          calc 4 * N * N = (4 * N) * N := by ring
            _ ≤ ((C.uMax + 1) * (C.uMax + 1)) * N := Nat.mul_le_mul_right N (by omega)
        have hab_le : a0 * b ≤ N := by
          have hpos : 0 < (C.uMax + 1) * (C.uMax + 1) := Nat.mul_pos (by omega) (by omega)
          exact Nat.le_of_mul_le_mul_left (le_trans hprod h4NN) hpos
        have hlcm := hA'.2 ha0 hb.2 (Ne.symm hb.1)
        have hlcm_le : Nat.lcm a0 b ≤ a0 * b :=
          Nat.le_of_dvd (Nat.mul_pos ha0_Icc.1 hb_Icc.1) (Nat.lcm_dvd (dvd_mul_right a0 b) (dvd_mul_left b a0))
        omega
      have hcov_er : ∀ b ∈ A'.erase a0, (1 : ℝ) / (b : ℝ) ≤ ∑ m ∈ multsOf N b, W C N m := by
        intro b hb; have hb_Icc := mem_Icc.mp (hA'.1 (mem_erase.mp hb).2)
        exact cov_main_le hD hden hcov hb_Icc.1 hb_Icc.2 (herase_u b hb)
      have hcov_a0 := cov_ov_le hD hden hcov ha0_Icc.1 ha0_Icc.2 hu0 ha0_hi
      have hdef_a0 : (1 : ℝ) / (a0 : ℝ) - (C.minCovOv : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a0 : ℝ)) ≤
          (ovNum : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
        have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
        have hsinvR : (0 : ℝ) < SINV := by norm_num [SINV]
        have ha0R : (0 : ℝ) < a0 := by exact_mod_cast ha0_Icc.1
        have haMinR : (0 : ℝ) < aMin := by exact_mod_cast haMin1
        have hPR : (0 : ℝ) < pOf C.nD := by exact_mod_cast (pOf_pos (nD := C.nD))
        have hstotR : (0 : ℝ) < STOT := by norm_num [STOT]
        have hsub_cast : ((C.den * SINV - C.minCovOv : ℕ) : ℝ) = (C.den : ℝ) * (SINV : ℝ) - (C.minCovOv : ℝ) := by
          rw [Nat.cast_sub hmin_le]; push_cast; rfl
        have h1 : (1 : ℝ) / (a0 : ℝ) - (C.minCovOv : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a0 : ℝ)) =
            ((C.den * SINV - C.minCovOv : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a0 : ℝ)) := by
          rw [hsub_cast]; field_simp [hdenR.ne', hsinvR.ne', ha0R.ne']
        rw [h1]
        have h2 : ((C.den * SINV - C.minCovOv : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (a0 : ℝ)) ≤
            ((C.den * SINV - C.minCovOv : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (aMin : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast ha0_min) (by positivity))
        have hovR : ((C.den * SINV - C.minCovOv : ℕ) : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ) ≤
            (ovNum : ℝ) * (aMin : ℝ) * (SINV : ℝ) := by exact_mod_cast hov_def
        have h3 : ((C.den * SINV - C.minCovOv : ℕ) : ℝ) / ((C.den : ℝ) * (SINV : ℝ) * (aMin : ℝ)) ≤
            (ovNum : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hovR hdenR.le
          linarith
        linarith
      have hsumA' : ∑ a ∈ A', (1 : ℝ) / (a : ℝ) = (1 : ℝ) / (a0 : ℝ) + ∑ b ∈ A'.erase a0, (1 : ℝ) / (b : ℝ) := by
        rw [← Finset.add_sum_erase A' _ ha0]
      have hsumW' : ∑ a ∈ A', ∑ m ∈ multsOf N a, W C N m =
          (∑ m ∈ multsOf N a0, W C N m) + ∑ b ∈ A'.erase a0, ∑ m ∈ multsOf N b, W C N m := by
        rw [← Finset.add_sum_erase A' _ ha0]
      have hsum_er := Finset.sum_le_sum hcov_er
      linarith
    · push Not at hov
      have hcov_all : ∀ a ∈ A', (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ multsOf N a, W C N m := fun a ha =>
        cov_main_le hD hden hcov (mem_Icc.mp (hA'.1 ha)).1 (mem_Icc.mp (hA'.1 ha)).2 (hov a ha)
      have hsum_all := Finset.sum_le_sum hcov_all
      have hov_nn : (0 : ℝ) ≤ (ovNum : ℝ) / ((C.den : ℝ) * (pOf C.nD : ℝ) * (STOT : ℝ)) := by positivity
      linarith
  have hall := sum_W_all_conc_le hD hu hden hAllOk
  let P := pOf C.nD
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (pOf_pos (nD := C.nD))
  have hdenR : (0 : ℝ) < C.den := by exact_mod_cast hden
  have hstotR : (0 : ℝ) < STOT := by norm_num [STOT]
  have hineqR : (iAvgUBNat C : ℝ) + (ovNum : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ) +
      (P : ℝ) * (C.den : ℝ) * (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ) ≤
      (P : ℝ) * (C.den : ℝ) * (STOT : ℝ) := by exact_mod_cast hineq
  have hdiv := div_le_div_of_nonneg_right hineqR (show (0 : ℝ) ≤ (C.den : ℝ) * (P : ℝ) * (STOT : ℝ) by positivity)
  have hlhs : ((iAvgUBNat C : ℝ) + (ovNum : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ) +
      (P : ℝ) * (C.den : ℝ) * (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ)) /
      ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) =
      ((iAvgUBNat C : ℝ) + (P : ℝ) * (concAllErrZ C N : ℝ)) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) +
        (ovNum : ℝ) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) +
        (ceilDiv (2 * d * STOT) (2 * N + 1) : ℝ) / (STOT : ℝ) := by
    field_simp [hdenR.ne', hPpos.ne', hstotR.ne']; ring
  have hrhs : ((P : ℝ) * (C.den : ℝ) * (STOT : ℝ)) / ((C.den : ℝ) * (P : ℝ) * (STOT : ℝ)) = 1 := by
    field_simp [hdenR.ne', hPpos.ne', hstotR.ne']
  linarith

lemma mod3_chain_sound {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax) (hden : 0 < C.den)
    (hcov : CovProp C) {iUb ovNum aMin NMax k lo hi s n : ℕ} {A : Finset ℕ}
    (hiUb : iAvgUBNat C = iUb) (haMin1 : 1 ≤ aMin) (hlo1 : 1 ≤ lo) (hhiMax : hi ≤ NMax + 1)
    (hsq : 4 * NMax ≤ (C.uMax + 1) * (C.uMax + 1)) (hsw_ov : 2 * NMax / aMin ≤ C.uSwHi)
    (hov_def : (C.den * SINV - C.minCovOv : ℕ) * pOf C.nD * STOT ≤ ovNum * aMin * SINV)
    (hmin_le : C.minCovOv ≤ C.den * SINV) (hlo : lo ≤ n) (hhi : n < hi)
    (hA : Erdos542.IsLcmFree n A) (hA_min : ∀ a ∈ A, aMin ≤ a)
    (hres : mod3ChainLoop C iUb ovNum k lo s = (hi, true)) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  unfold mod3ChainLoop at hres
  induction k generalizing lo s with
  | zero => simp only [mod3ChainLoopGo, Prod.mk.injEq, and_true] at hres; omega
  | succ m ih =>
    simp only [mod3ChainLoopGo] at hres
    split_ifs at hres with hok
    · have hmono_end : ∀ k' cur' s' hi',
          mod3ChainLoopGo C iUb ovNum (buildDcList C (nBOf C.uMax) 1) k' cur' s' = (hi', true) → cur' ≤ hi' := by
        intro k'; induction k' with
        | zero => intro cur' s' hi' h; simp only [mod3ChainLoopGo, Prod.mk.injEq, and_true] at h; omega
        | succ r ihr =>
          intro cur' s' hi' h; simp only [mod3ChainLoopGo] at h
          split_ifs at h
          · have := ihr _ _ _ h; omega
          · simp at h
      have hlo_le_max : lo ≤ NMax := by
        have := hmono_end m (lo + (s &&& 1023) + 1) (s >>> 10) hi hres; omega
      by_cases hle : n ≤ lo + (s &&& 1023)
      · exact mod3_anchor_sound hD hu hden hcov hiUb haMin1 hlo1 hlo_le_max hsq hsw_ov hov_def hmin_le hlo hle hA hA_min hok
      · exact ih (by omega) (by omega) hres
    · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at hres


-- ============================================================================
-- Section 7: Concrete certificates and kernel verifications
-- ============================================================================


end OMA.Finite542Modular
