import Core0

open Finset
namespace OMA.Finite542Modular
def d0Unpack : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, s, acc =>
      let w := s &&& 1048575
      d0Unpack k (s >>> 20) (acc ||| ((w >>> 10) <<< (10 * (w &&& 1023))))

def d0W (N ePack m : ℕ) : ℕ :=
  (if N / 2 < m then 256 else 0) + ((ePack >>> (10 * m)) &&& 1023)

def d0CovLoop (N ePack a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => d0CovLoop N ePack a k (acc + d0W N ePack ((k + 1) * a) * (SINV / (k + 1)))

def d0CovAllLoop (N ePack : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | a + 2 => if 256 * SINV ≤ d0CovLoop N ePack (a + 2) (N / (a + 2)) 0 then d0CovAllLoop N ePack (a + 1) else false

def d0MassLoop (N ePack : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | 1, acc => acc
  | m + 2, acc => d0MassLoop N ePack (m + 1) (acc + d0W N ePack (m + 2) * ceilDiv SINV (m + 2))

def d0TailLoop (N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => d0TailLoop N d (acc + ceilDiv SINV (N + d + 1))

def d0AnchorOk (N N_next ePack : ℕ) : Bool :=
  decide (N ≤ N_next) &&
  d0CovAllLoop N ePack N &&
  decide (d0MassLoop N ePack N 0 + 256 * d0TailLoop N (N_next - N) 0 ≤ 256 * SINV)

def d0ChainCheck (cur : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ × Bool
  | [] => (cur, true)
  | (N, N_next, _, spPack) :: rest =>
      if N = cur ∧ d0AnchorOk N N_next spPack = true then
        d0ChainCheck (N_next + 1) rest
      else (cur, false)

lemma d0CovLoop_eq (N ePack a q acc : ℕ) :
    d0CovLoop N ePack a q acc = acc + ∑ k ∈ Icc 1 q, d0W N ePack (k * a) * (SINV / k) := by
  induction q generalizing acc with
  | zero => simp [d0CovLoop]
  | succ q ih =>
    simp only [d0CovLoop]
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    omega

lemma d0CovAllLoop_sound {N ePack m : ℕ} (h : d0CovAllLoop N ePack m = true) :
    ∀ a, 2 ≤ a → a ≤ m → 256 * SINV ≤ ∑ k ∈ Icc 1 (N / a), d0W N ePack (k * a) * (SINV / k) := by
  induction m with
  | zero => intro a ha1 ha2; omega
  | succ m ih =>
    cases m with
    | zero => intro a ha1 ha2; omega
    | succ m' =>
      intro a ha2 hale
      dsimp only [d0CovAllLoop] at h
      split_ifs at h with hcov
      · by_cases heq : a = m' + 2
        · subst heq
          rw [d0CovLoop_eq, zero_add] at hcov
          exact hcov
        · exact ih h a ha2 (by omega)

lemma d0MassLoop_eq (N ePack m acc : ℕ) :
    d0MassLoop N ePack m acc = acc + ∑ j ∈ Icc 2 m, d0W N ePack j * ceilDiv SINV j := by
  induction m generalizing acc with
  | zero => simp [d0MassLoop]
  | succ m ih =>
    cases m with
    | zero => simp [d0MassLoop]
    | succ m' =>
      dsimp only [d0MassLoop]
      rw [ih, show m' + 2 = (m' + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 2 ≤ (m' + 1) + 1)]
      omega

lemma d0TailLoop_eq (N d acc : ℕ) :
    d0TailLoop N d acc = acc + ∑ m ∈ Ioc N (N + d), ceilDiv SINV m := by
  induction d generalizing acc with
  | zero => simp [d0TailLoop]
  | succ d ih =>
    simp only [d0TailLoop]
    rw [ih]
    have h1 : N + (d + 1) = (N + d) + 1 := by omega
    rw [h1, Finset.sum_Ioc_succ_top (by omega : N ≤ N + d)]
    omega

lemma d0_anchor_sound {N N_next ePack n : ℕ} {A : Finset ℕ}
    (hN2 : 2 ≤ N) (hlo : N ≤ n) (hhi : n ≤ N_next)
    (hA : Erdos542.IsLcmFree n A) (hA2 : ∀ a ∈ A, 2 ≤ a)
    (hok : d0AnchorOk N N_next ePack = true) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  unfold d0AnchorOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hNN, hcov⟩, hmass⟩ := hok
  rw [d0MassLoop_eq, zero_add, d0TailLoop_eq, zero_add, Nat.add_sub_of_le hNN] at hmass
  have hcov_all := d0CovAllLoop_sound hcov
  have hsplit := anchor_split (N := N) (N' := N_next) hA hhi
  let Alo := A.filter (· ≤ N)
  let M : ℕ → Finset ℕ := fun a => (Icc 1 (N / a)).image (fun k => k * a)
  have hM_sub : ∀ a ∈ Alo, M a ⊆ Icc 2 N := by
    intro a ha m hm
    rw [mem_filter] at ha
    rw [mem_image] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [mem_Icc] at hk
    have ha2 : 2 ≤ a := hA2 a ha.1
    have hka : k * a ≤ N := le_trans (Nat.mul_le_mul_right a hk.2) (Nat.div_mul_le_self N a)
    exact mem_Icc.mpr ⟨by nlinarith, hka⟩
  have hM_disj : (Alo : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    rw [Finset.mem_coe, mem_filter] at ha hb
    rw [mem_image] at hma hmb
    obtain ⟨ka, hka, rfl⟩ := hma
    obtain ⟨kb, hkb, hEq⟩ := hmb
    rw [mem_Icc] at hka hkb
    have ha2 := hA2 a ha.1
    have hpos : 0 < ka * a := Nat.mul_pos (by omega) (by omega)
    have hleN : ka * a ≤ N := le_trans (Nat.mul_le_mul_right a hka.2) (Nat.div_mul_le_self N a)
    have hdvd : Nat.lcm a b ∣ ka * a := Nat.lcm_dvd (dvd_mul_left a ka) (hEq ▸ dvd_mul_left b kb)
    have hlcm_le := Nat.le_of_dvd hpos hdvd
    have hlcm_gt := hA.2 ha.1 hb.1 hab
    omega
  let Wd : ℕ → ℝ := fun m => (d0W N ePack m : ℝ) / (256 * (m : ℝ))
  have hWd_nn : ∀ m, 0 ≤ Wd m := fun m => by dsimp only [Wd]; positivity
  have hM_cov : ∀ a ∈ Alo, (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ M a, Wd m := by
    intro a ha
    rw [mem_filter] at ha
    have ha2 : 2 ≤ a := hA2 a ha.1
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hinj : Set.InjOn (fun k : ℕ => k * a) (Icc 1 (N / a)) :=
      fun _ _ _ _ hxy => Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) hxy
    rw [Finset.sum_image hinj]
    have hnat_cov := hcov_all a ha2 ha.2
    have hnat_covR : (256 : ℝ) * (SINV : ℝ) ≤
        ∑ k ∈ Icc 1 (N / a), (d0W N ePack (k * a) : ℝ) * ((SINV / k : ℕ) : ℝ) := by
      have : ((256 * SINV : ℕ) : ℝ) ≤
          ((∑ k ∈ Icc 1 (N / a), d0W N ePack (k * a) * (SINV / k) : ℕ) : ℝ) := by
        exact_mod_cast hnat_cov
      rw [Nat.cast_sum] at this; simp only [Nat.cast_mul] at this; exact this
    have hterm_le : ∀ k ∈ Icc 1 (N / a),
        (d0W N ePack (k * a) : ℝ) * ((SINV / k : ℕ) : ℝ) / (256 * (SINV : ℝ) * (a : ℝ)) ≤
          Wd (k * a) := by
      intro k hk
      rw [mem_Icc] at hk
      have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hfl : ((SINV / k : ℕ) : ℝ) ≤ (SINV : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hkR]; exact_mod_cast Nat.div_mul_le_self SINV k
      dsimp only [Wd]
      have h1 := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg (d0W N ePack (k * a)))
      have h2 := div_le_div_of_nonneg_right h1
        (show (0 : ℝ) ≤ 256 * (SINV : ℝ) * (a : ℝ) by positivity)
      have heq : (d0W N ePack (k * a) : ℝ) * ((SINV : ℝ) / (k : ℝ)) / (256 * (SINV : ℝ) * (a : ℝ)) =
          (d0W N ePack (k * a) : ℝ) / (256 * ((k * a : ℕ) : ℝ)) := by
        push_cast; field_simp [hkR.ne', ha_pos.ne', (show (SINV : ℝ) ≠ 0 by norm_num [SINV])]
      linarith
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [← Finset.sum_div] at hsum1
    have hdiv := div_le_div_of_nonneg_right hnat_covR
      (show (0 : ℝ) ≤ 256 * (SINV : ℝ) * (a : ℝ) by positivity)
    have hlhs : (256 : ℝ) * (SINV : ℝ) / (256 * (SINV : ℝ) * (a : ℝ)) = (1 : ℝ) / (a : ℝ) := by
      field_simp [ha_pos.ne', (show (SINV : ℝ) ≠ 0 by norm_num [SINV])]
    linarith
  have hAlo_le : ∑ a ∈ Alo, (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ Icc 2 N, Wd m := by
    calc ∑ a ∈ Alo, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Alo, ∑ m ∈ M a, Wd m := Finset.sum_le_sum hM_cov
      _ = ∑ m ∈ Alo.biUnion M, Wd m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ Icc 2 N, Wd m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hM_sub) (fun m _ _ => hWd_nn m)
  have hWd_ub : ∑ m ∈ Icc 2 N, Wd m ≤
      ((∑ m ∈ Icc 2 N, d0W N ePack m * ceilDiv SINV m : ℕ) : ℝ) / (256 * (SINV : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum; intro m hm; rw [mem_Icc] at hm
    have hm_pos : 0 < m := by omega
    have hinv : (1 : ℝ) / (m : ℝ) ≤ (ceilDiv SINV m : ℝ) / (SINV : ℝ) := by
      rw [le_div_iff₀ (by norm_num [SINV] : (0 : ℝ) < SINV)]
      have : (1 : ℝ) / (m : ℝ) * (SINV : ℝ) = (SINV : ℝ) / (m : ℝ) := by ring
      rw [this]; exact div_le_ceilDiv hm_pos
    dsimp only [Wd]
    have hmul := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ (d0W N ePack m : ℝ) / 256 by positivity)
    have h1 : (d0W N ePack m : ℝ) / 256 * ((1 : ℝ) / (m : ℝ)) = (d0W N ePack m : ℝ) / (256 * (m : ℝ)) := by ring
    have h2 : (d0W N ePack m : ℝ) / 256 * ((ceilDiv SINV m : ℝ) / (SINV : ℝ)) =
        ((d0W N ePack m * ceilDiv SINV m : ℕ) : ℝ) / (256 * (SINV : ℝ)) := by push_cast; ring
    linarith
  have htail_ub : ∑ m ∈ Ioc N N_next, (1 : ℝ) / (m : ℝ) ≤
      (256 * ((∑ m ∈ Ioc N N_next, ceilDiv SINV m : ℕ) : ℝ)) / (256 * (SINV : ℝ)) := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum; intro m hm; rw [mem_Ioc] at hm
    have hm_pos : 0 < m := by omega
    have hinv : (1 : ℝ) / (m : ℝ) ≤ (ceilDiv SINV m : ℝ) / (SINV : ℝ) := by
      rw [le_div_iff₀ (by norm_num [SINV] : (0 : ℝ) < SINV)]
      have : (1 : ℝ) / (m : ℝ) * (SINV : ℝ) = (SINV : ℝ) / (m : ℝ) := by ring
      rw [this]; exact div_le_ceilDiv hm_pos
    have h2 : 256 * (ceilDiv SINV m : ℝ) / (256 * (SINV : ℝ)) = (ceilDiv SINV m : ℝ) / (SINV : ℝ) := by field_simp
    linarith
  have hmassR : ((∑ m ∈ Icc 2 N, d0W N ePack m * ceilDiv SINV m : ℕ) : ℝ) +
      256 * ((∑ m ∈ Ioc N N_next, ceilDiv SINV m : ℕ) : ℝ) ≤ 256 * (SINV : ℝ) := by
    exact_mod_cast hmass
  have htot : ((∑ m ∈ Icc 2 N, d0W N ePack m * ceilDiv SINV m : ℕ) : ℝ) / (256 * (SINV : ℝ)) +
      (256 * ((∑ m ∈ Ioc N N_next, ceilDiv SINV m : ℕ) : ℝ)) / (256 * (SINV : ℝ)) ≤ 1 := by
    rw [← add_div, div_le_one (by norm_num [SINV] : (0 : ℝ) < 256 * (SINV : ℝ))]; exact hmassR
  linarith

lemma d0_chain_sound {lo hi n : ℕ} {A : Finset ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (hres : d0ChainCheck lo L = (hi, true))
    (hlo2 : 2 ≤ lo) (hlo : lo ≤ n) (hhi : n < hi)
    (hA : Erdos542.IsLcmFree n A) (hA2 : ∀ a ∈ A, 2 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  induction L generalizing lo with
  | nil => simp only [d0ChainCheck, Prod.mk.injEq, and_true] at hres; omega
  | cons hd tl ih =>
    rcases hd with ⟨N, N_next, len, spPack⟩
    simp only [d0ChainCheck] at hres
    split_ifs at hres with hcond
    · obtain ⟨rfl, hok⟩ := hcond
      by_cases hle : n ≤ N_next
      · exact d0_anchor_sound hlo2 hlo hle hA hA2 hok
      · have hNN : N ≤ N_next := by
          unfold d0AnchorOk at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1
        exact ih hres (by omega) (by omega)
    · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at hres


-- ============================================================================
-- Section 3: Unified divisors (`P ∈ {6, 30, 210}`) and `f1 = 48` bands
-- ============================================================================


end OMA.Finite542Modular
