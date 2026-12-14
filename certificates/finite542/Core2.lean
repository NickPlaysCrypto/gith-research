import Core1

open Finset
namespace OMA.Finite542Modular
def divAt (i : ℕ) : ℕ :=
  match i with
  | 0 => 1   | 1 => 2   | 2 => 3   | 3 => 6
  | 4 => 5   | 5 => 10  | 6 => 15  | 7 => 30
  | 8 => 7   | 9 => 14  | 10 => 21 | 11 => 42
  | 12 => 35 | 13 => 70 | 14 => 105 | 15 => 210
  | _ => 1

def pOf (nD : ℕ) : ℕ :=
  if nD = 4 then 6 else if nD = 8 then 30 else 210

def cntOf (nD i : ℕ) : ℕ :=
  if nD = 4 then
    match i with | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1 | _ => 0
  else if nD = 8 then
    match i with | 0 => 8 | 1 => 8 | 2 => 4 | 3 => 4 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 1 | _ => 0
  else
    match i with
    | 0 => 48 | 1 => 48 | 2 => 24 | 3 => 24 | 4 => 12 | 5 => 12 | 6 => 6 | 7 => 6
    | 8 => 8  | 9 => 8  | 10 => 4 | 11 => 4 | 12 => 2 | 13 => 2 | 14 => 1 | 15 => 1 | _ => 0

def gcdIdxPack6   : ℕ := 0x12103
def gcdIdxPack30  : ℕ := 0x12143012503016103052103412107
def gcdIdxPack210 : ℕ := 0x1214381250309610305a1034129070121c301250b01610385210349210701a143012d0301618305210b41210781214309250301e10305290341218701214b0125038161030d210341a10701294301258301610b052103c1210709214301a50301690305218341210f

def gcdIdxP (nD m : ℕ) : ℕ :=
  if nD = 4 then (gcdIdxPack6 >>> ((m % 6) <<< 2)) &&& 15
  else if nD = 8 then (gcdIdxPack30 >>> ((m % 30) <<< 2)) &&& 15
  else (gcdIdxPack210 >>> ((m % 210) <<< 2)) &&& 15

def gTab6_0 : ℕ := 0x12103
def gTab6_1 : ℕ := 0x113113
def gTab6_2 : ℕ := 0x232323
def gTab6_3 : ℕ := 0x333333
def gTab30_0 : ℕ := 0x12143012503016103052103412107
def gTab30_1 : ℕ := 0x113153113513117113153113513117
def gTab30_2 : ℕ := 0x232363232723236323272323632327
def gTab30_3 : ℕ := 0x333373333733337333373333733337
def gTab30_4 : ℕ := 0x456547456547456547456547456547
def gTab30_5 : ℕ := 0x557557557557557557557557557557
def gTab30_6 : ℕ := 0x676767676767676767676767676767
def gTab30_7 : ℕ := 0x777777777777777777777777777777
def gTab210_0 : ℕ := 0x1214381250309610305a1034129070121c301250b01610385210349210701a143012d0301618305210b41210781214309250301e10305290341218701214b0125038161030d210341a10701294301258301610b052103c1210709214301a50301690305218341210f
def gTab210_1 : ℕ := 0x11315391351319711315b1135139171131d311351b11711395311359311711b153113d1311719315311b51311791315319351311f11315391351319711315b1135139171131d311351b11711395311359311711b153113d1311719315311b51311791315319351311f
def gTab210_2 : ℕ := 0x232363a327232b632327a323632b272323e323272b236323a723236b232723a363232f232363a327232b632327a323632b272323e323272b236323a723236b232723a363232f232363a327232b632327a323632b272323e323272b236323a723236b232723a363232f
def gTab210_3 : ℕ := 0x333373b337333b733337b333733b373333f333373b337333b733337b333733b373333f333373b337333b733337b333733b373333f333373b337333b733337b333733b373333f333373b337333b733337b333733b373333f333373b337333b733337b333733b373333f
def gTab210_4 : ℕ := 0x456547c565474d654745e547456d474565c745654f456547c565474d654745e547456d474565c745654f456547c565474d654745e547456d474565c745654f456547c565474d654745e547456d474565c745654f456547c565474d654745e547456d474565c745654f
def gTab210_5 : ℕ := 0x557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f557557d575575d755755f
def gTab210_6 : ℕ := 0x676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f676767e767676f
def gTab210_7 : ℕ := 0x777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f777777f
def gTab210_8 : ℕ := 0x89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f89a9cb89ad8b89e98b8da98bc9a98f
def gTab210_9 : ℕ := 0x99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f99b9db99bd9b99f
def gTab210_10 : ℕ := 0xababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabafababebabaf
def gTab210_11 : ℕ := 0xbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbfbbbbf
def gTab210_12 : ℕ := 0xcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcfcdedcf
def gTab210_13 : ℕ := 0xddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddfddf
def gTab210_14 : ℕ := 0xefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefef
def gTab210_15 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def gTab6 (gi : ℕ) : ℕ :=
  match gi with | 0 => gTab6_0 | 1 => gTab6_1 | 2 => gTab6_2 | 3 => gTab6_3 | _ => 0

def gTab30 (gi : ℕ) : ℕ :=
  match gi with
  | 0 => gTab30_0 | 1 => gTab30_1 | 2 => gTab30_2 | 3 => gTab30_3
  | 4 => gTab30_4 | 5 => gTab30_5 | 6 => gTab30_6 | 7 => gTab30_7 | _ => 0

def gTab210 (gi : ℕ) : ℕ :=
  match gi with
  | 0 => gTab210_0   | 1 => gTab210_1   | 2 => gTab210_2   | 3 => gTab210_3
  | 4 => gTab210_4   | 5 => gTab210_5   | 6 => gTab210_6   | 7 => gTab210_7
  | 8 => gTab210_8   | 9 => gTab210_9   | 10 => gTab210_10 | 11 => gTab210_11
  | 12 => gTab210_12 | 13 => gTab210_13 | 14 => gTab210_14 | 15 => gTab210_15
  | _ => 0

def gTabP (nD gi : ℕ) : ℕ :=
  if nD = 4 then gTab6 gi else if nD = 8 then gTab30 gi else gTab210 gi

def multCntP (nD a di : ℕ) : ℕ :=
  let P := pOf nD
  ((range P).filter fun r => Nat.gcd (a * r) P = divAt di).card

def ValidND (nD : ℕ) : Prop := nD = 4 ∨ nD = 8 ∨ nD = 16

lemma pOf_pos {nD : ℕ} : 0 < pOf nD := by unfold pOf; split_ifs <;> omega
lemma divAt_pos {i : ℕ} : 0 < divAt i := by unfold divAt; split <;> omega

lemma divAt_dvd_pOf {nD i : ℕ} (hD : ValidND nD) (hi : i < nD) : divAt i ∣ pOf nD := by
  rcases hD with rfl | rfl | rfl
  · have h : ∀ k < 4, divAt k ∣ pOf 4 := by decide +kernel
    exact h i hi
  · have h : ∀ k < 8, divAt k ∣ pOf 8 := by decide +kernel
    exact h i hi
  · have h : ∀ k < 16, divAt k ∣ pOf 16 := by decide +kernel
    exact h i hi

lemma divAt_inj {i j : ℕ} (hi : i < 16) (hj : j < 16) (h : divAt i = divAt j) : i = j := by
  have hdec : ∀ a < 16, ∀ b < 16, divAt a = divAt b → a = b := by decide +kernel
  exact hdec i hi j hj h

lemma nD_le_16 {nD : ℕ} (hD : ValidND nD) : nD ≤ 16 := by
  rcases hD with rfl | rfl | rfl <;> omega

lemma gcd_mod_P (m P : ℕ) : Nat.gcd m P = Nat.gcd (m % P) P := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

lemma gcdIdxP_lt {nD : ℕ} (hD : ValidND nD) (m : ℕ) : gcdIdxP nD m < nD := by
  rcases hD with rfl | rfl | rfl
  · have h : ∀ r < 6, ((gcdIdxPack6 >>> (r <<< 2)) &&& 15) < 4 := by decide +kernel
    exact h (m % 6) (Nat.mod_lt m (by decide))
  · have h : ∀ r < 30, ((gcdIdxPack30 >>> (r <<< 2)) &&& 15) < 8 := by decide +kernel
    exact h (m % 30) (Nat.mod_lt m (by decide))
  · have h : ∀ r < 210, ((gcdIdxPack210 >>> (r <<< 2)) &&& 15) < 16 := by decide +kernel
    exact h (m % 210) (Nat.mod_lt m (by decide))

lemma divAt_gcdIdxP {nD : ℕ} (hD : ValidND nD) (m : ℕ) :
    divAt (gcdIdxP nD m) = Nat.gcd m (pOf nD) := by
  rcases hD with rfl | rfl | rfl
  · rw [pOf]; simp only [↓reduceIte]; rw [gcd_mod_P m 6]
    have h : ∀ r < 6, divAt ((gcdIdxPack6 >>> (r <<< 2)) &&& 15) = Nat.gcd r 6 := by decide +kernel
    exact h (m % 6) (Nat.mod_lt m (by decide))
  · rw [pOf]; simp only [show (8 : ℕ) ≠ 4 by decide, ↓reduceIte]; rw [gcd_mod_P m 30]
    have h : ∀ r < 30, divAt ((gcdIdxPack30 >>> (r <<< 2)) &&& 15) = Nat.gcd r 30 := by decide +kernel
    exact h (m % 30) (Nat.mod_lt m (by decide))
  · rw [pOf]; simp only [show (16 : ℕ) ≠ 4 by decide, show (16 : ℕ) ≠ 8 by decide, ↓reduceIte]; rw [gcd_mod_P m 210]
    have h : ∀ r < 210, divAt ((gcdIdxPack210 >>> (r <<< 2)) &&& 15) = Nat.gcd r 210 := by decide +kernel
    exact h (m % 210) (Nat.mod_lt m (by decide))

lemma gcdIdxP_eq_of_gcd_eq {nD a b : ℕ} (hD : ValidND nD)
    (h : Nat.gcd a (pOf nD) = Nat.gcd b (pOf nD)) : gcdIdxP nD a = gcdIdxP nD b :=
  divAt_inj (lt_of_lt_of_le (gcdIdxP_lt hD a) (nD_le_16 hD))
    (lt_of_lt_of_le (gcdIdxP_lt hD b) (nD_le_16 hD))
    (by rw [divAt_gcdIdxP hD, divAt_gcdIdxP hD, h])

lemma gcd_mul_eq_gcd_mul_gcd (a b P : ℕ) :
    Nat.gcd (a * b) P = Nat.gcd (a * Nat.gcd b P) P := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (a * b) P ∣ a * b := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a * b) P ∣ a * P := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) a
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h1 h2
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul_left a (Nat.gcd_dvd_left b P))
    · exact Nat.gcd_dvd_right _ _

lemma gTabP_eq_gcdIdxP_mul {nD gi : ℕ} (hD : ValidND nD) (hgi : gi < nD) (j : ℕ) :
    ((gTabP nD gi >>> ((j % pOf nD) <<< 2)) &&& 15) = gcdIdxP nD (j * divAt gi) := by
  have hmul : ∀ (P : ℕ), Nat.gcd ((j % P) * divAt gi) P = Nat.gcd (j * divAt gi) P := fun P => by
    rw [gcd_mod_P ((j % P) * divAt gi) P, gcd_mod_P (j * divAt gi) P,
      Nat.mul_mod (j % P), Nat.mul_mod j, Nat.mod_mod]
  rcases hD with rfl | rfl | rfl
  · change ((gTabP 4 gi >>> ((j % 6) <<< 2)) &&& 15) = gcdIdxP 4 (j * divAt gi)
    have h1 : ∀ g0 < 4, ∀ r < 6, ((gTabP 4 g0 >>> (r <<< 2)) &&& 15) = gcdIdxP 4 (r * divAt g0) := by decide +kernel
    rw [h1 gi hgi (j % 6) (Nat.mod_lt j (by decide))]
    exact gcdIdxP_eq_of_gcd_eq (Or.inl rfl) (hmul 6)
  · change ((gTabP 8 gi >>> ((j % 30) <<< 2)) &&& 15) = gcdIdxP 8 (j * divAt gi)
    have h1 : ∀ g0 < 8, ∀ r < 30, ((gTabP 8 g0 >>> (r <<< 2)) &&& 15) = gcdIdxP 8 (r * divAt g0) := by decide +kernel
    rw [h1 gi hgi (j % 30) (Nat.mod_lt j (by decide))]
    exact gcdIdxP_eq_of_gcd_eq (Or.inr (Or.inl rfl)) (hmul 30)
  · change ((gTabP 16 gi >>> ((j % 210) <<< 2)) &&& 15) = gcdIdxP 16 (j * divAt gi)
    have h1 : ∀ g0 < 16, ∀ r < 210, ((gTabP 16 g0 >>> (r <<< 2)) &&& 15) = gcdIdxP 16 (r * divAt g0) := by decide +kernel
    rw [h1 gi hgi (j % 210) (Nat.mod_lt j (by decide))]
    exact gcdIdxP_eq_of_gcd_eq (Or.inr (Or.inr rfl)) (hmul 210)

lemma gcdIdxP_mul_eq {nD : ℕ} (hD : ValidND nD) (j b : ℕ) :
    gcdIdxP nD (j * b) = gcdIdxP nD (j * divAt (gcdIdxP nD b)) := by
  apply gcdIdxP_eq_of_gcd_eq hD
  rw [divAt_gcdIdxP hD]
  exact gcd_mul_eq_gcd_mul_gcd j b (pOf nD)

lemma cntOf_eq_multCntP_one {nD di : ℕ} (hD : ValidND nD) (hdi : di < nD) :
    cntOf nD di = multCntP nD 1 di := by
  rcases hD with rfl | rfl | rfl
  · have h : ∀ i < 4, cntOf 4 i = multCntP 4 1 i := by decide +kernel
    exact h di hdi
  · have h : ∀ i < 8, cntOf 8 i = multCntP 8 1 i := by decide +kernel
    exact h di hdi
  · have h : ∀ i < 16, cntOf 16 i = multCntP 16 1 i := by decide +kernel
    exact h di hdi

lemma card_dvd_mul_range {P a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hkP : k ∣ P) :
    (((range P).filter (fun r => k ∣ a * r)).card : ℝ) = ((a : ℝ) * (P : ℝ)) / (Nat.lcm a k : ℝ) := by
  let g := Nat.gcd a k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k ha
  let k' := k / g
  have hk'_pos : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right a k)) hg_pos
  have hgk' : g * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right a k)
  have hk'_dvd_P : k' ∣ P := dvd_trans ⟨g, by rw [mul_comm]; exact hgk'.symm⟩ hkP
  have hcop : Nat.Coprime (a / g) k' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hiff : ∀ r, k ∣ a * r ↔ k' ∣ r := by
    intro r
    have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a k)).symm
    constructor
    · intro h
      have h1 : g * k' ∣ g * ((a / g) * r) := by rw [hgk', ← mul_assoc, ← ha_eq]; exact h
      have h2 : k' ∣ (a / g) * r := (mul_dvd_mul_iff_left hg_pos.ne').mp h1
      exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm) h2
    · intro h
      rw [← hgk', ha_eq, mul_assoc]
      exact mul_dvd_mul_left g (dvd_mul_of_dvd_right h (a / g))
  have hfilt : (range P).filter (fun r => k ∣ a * r) = (range (P / k')).image (fun t => k' * t) := by
    ext r; simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hrP, hrk⟩
      obtain ⟨t, rfl⟩ := (hiff r).mp hrk
      refine ⟨t, ?_, rfl⟩
      have hP_eq : P = k' * (P / k') := (Nat.mul_div_cancel' hk'_dvd_P).symm
      rw [hP_eq] at hrP; exact lt_of_mul_lt_mul_left hrP (Nat.zero_le k')
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (hiff (k' * t)).mpr (dvd_mul_right k' t)⟩
      have hP_eq : P = k' * (P / k') := (Nat.mul_div_cancel' hk'_dvd_P).symm
      rw [hP_eq]; exact Nat.mul_lt_mul_of_pos_left ht hk'_pos
  rw [hfilt, Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hk'_pos hxy),
    Finset.card_range]
  have hglcm : g * Nat.lcm a k = a * k := Nat.gcd_mul_lcm a k
  have hmul_lcm : (P / k') * Nat.lcm a k = a * P := by
    have hP_eq : k' * (P / k') = P := Nat.mul_div_cancel' hk'_dvd_P
    have hlcm_eq : g * Nat.lcm a k = g * (a * k') := by rw [hglcm, ← hgk']; ring
    have hlcm_k' : Nat.lcm a k = a * k' := Nat.eq_of_mul_eq_mul_left hg_pos hlcm_eq
    rw [hlcm_k']; nlinarith
  have hlcm_pos : (0 : ℝ) < Nat.lcm a k := by exact_mod_cast (Nat.lcm_pos ha hk)
  rw [eq_div_iff hlcm_pos.ne']
  exact_mod_cast hmul_lcm

-- Unified `f1 = 48` bands
def bandOf (t : ℕ) : ℕ :=
  if t ≤ 48 then t - 2
  else if t ≤ 96 then 47 + (t - 49) / 2
  else if t ≤ 192 then 71 + (t - 97) / 4
  else if t ≤ 384 then 95 + (t - 193) / 8
  else 119 + (t - 385) / 16

def loOf (bi : ℕ) : ℕ :=
  if bi < 47 then bi + 2
  else if bi < 71 then 49 + 2 * (bi - 47)
  else if bi < 95 then 97 + 4 * (bi - 71)
  else if bi < 119 then 193 + 8 * (bi - 95)
  else 385 + 16 * (bi - 119)

def hiOf (uMax bi : ℕ) : ℕ :=
  min (if bi < 47 then bi + 2
       else if bi < 71 then 50 + 2 * (bi - 47)
       else if bi < 95 then 100 + 4 * (bi - 71)
       else if bi < 119 then 200 + 8 * (bi - 95)
       else 400 + 16 * (bi - 119)) uMax

def nBOf (uMax : ℕ) : ℕ := bandOf uMax + 1

lemma loOf_ge_two (bi : ℕ) : 2 ≤ loOf bi := by unfold loOf; split_ifs <;> omega

lemma loOf_le_iff {t bi : ℕ} (ht2 : 2 ≤ t) : loOf bi ≤ t ↔ bi ≤ bandOf t := by
  unfold loOf bandOf; split_ifs <;> omega

lemma le_hiOf_iff {uMax t bi : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ uMax) :
    t ≤ hiOf uMax bi ↔ bandOf t ≤ bi := by
  unfold hiOf bandOf; split_ifs <;> omega

lemma loOf_le_hiOf {uMax bi : ℕ} (hu : 2 ≤ uMax) (hbi : bi < nBOf uMax) :
    loOf bi ≤ hiOf uMax bi := by
  dsimp only [nBOf] at hbi
  unfold bandOf at hbi
  unfold loOf hiOf
  split_ifs at hbi ⊢ <;> omega

lemma hiOf_le_uMax (uMax bi : ℕ) : hiOf uMax bi ≤ uMax := Nat.min_le_right _ _

lemma loOf_succ_eq_hiOf_succ {uMax bi : ℕ} (hu : 2 ≤ uMax) (hbi : bi + 1 < nBOf uMax) :
    loOf (bi + 1) = hiOf uMax bi + 1 := by
  dsimp only [nBOf] at hbi
  unfold bandOf at hbi
  unfold loOf hiOf
  split_ifs at hbi ⊢ <;> omega

lemma bandOf_lt {uMax t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ uMax) : bandOf t < nBOf uMax := by
  dsimp only [nBOf]; unfold bandOf; split_ifs <;> omega

lemma bandOf_eq_iff {uMax t bi : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ uMax) :
    bandOf t = bi ↔ loOf bi ≤ t ∧ t ≤ hiOf uMax bi := by
  rw [loOf_le_iff ht2, le_hiOf_iff ht2 ht]; omega


-- ============================================================================
-- Section 4: Unified `PCert`, Mobius `cInt`, coverage & divisibility sum
-- ============================================================================

structure PCert where
  nD : ℕ
  uMax : ℕ
  uSwHi : ℕ
  den : ℕ
  minCovOv : ℕ
  wPack : ℕ → ℕ

def wInt (C : PCert) (bi di : ℕ) : ℕ :=
  if bi < nBOf C.uMax then (C.wPack di >>> (18 * bi)) &&& 262143 else 0

-- Exact 4-bit Boolean-cube Mobius transform (zero `cPack` storage, zero `cPackOk` checks!)
def mobius16 (w : ℕ → ℤ) : ℕ → ℤ
  | 0  => w 0
  | 1  => w 1 - w 0
  | 2  => w 2 - w 0
  | 3  => w 3 - w 2 - w 1 + w 0
  | 4  => w 4 - w 0
  | 5  => w 5 - w 4 - w 1 + w 0
  | 6  => w 6 - w 4 - w 2 + w 0
  | 7  => w 7 - w 6 - w 5 + w 4 - w 3 + w 2 + w 1 - w 0
  | 8  => w 8 - w 0
  | 9  => w 9 - w 8 - w 1 + w 0
  | 10 => w 10 - w 8 - w 2 + w 0
  | 11 => w 11 - w 10 - w 9 + w 8 - w 3 + w 2 + w 1 - w 0
  | 12 => w 12 - w 8 - w 4 + w 0
  | 13 => w 13 - w 12 - w 9 + w 8 - w 5 + w 4 + w 1 - w 0
  | 14 => w 14 - w 12 - w 10 + w 8 - w 6 + w 4 + w 2 - w 0
  | 15 => w 15 - w 14 - w 13 + w 12 - w 11 + w 10 + w 9 - w 8 - w 7 + w 6 + w 5 - w 4 + w 3 - w 2 - w 1 + w 0
  | _  => 0

def cInt (C : PCert) (bi ki : ℕ) : ℤ :=
  mobius16 (fun i => (wInt C bi i : ℤ)) ki

lemma mobius16_sum_4 (w : ℕ → ℤ) {di : ℕ} (hdi : di < 4) :
    w di = ∑ ki ∈ range 4, if divAt ki ∣ divAt di then mobius16 w ki else 0 := by
  interval_cases di <;> (simp [Finset.sum_range_succ, divAt, mobius16]; try ring)

lemma mobius16_shift4 (w : ℕ → ℤ) {ki : ℕ} (hki : ki < 4) :
    mobius16 w (ki + 4) = mobius16 (fun j => w (j + 4) - w j) ki := by
  interval_cases ki <;> (simp [mobius16]; try ring)

lemma mobius16_sum_8 (w : ℕ → ℤ) {di : ℕ} (hdi : di < 8) :
    w di = ∑ ki ∈ range 8, if divAt ki ∣ divAt di then mobius16 w ki else 0 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add]
  by_cases h4 : di < 4
  · have hzero : ∀ d < 4, ∀ k < 4, ¬ divAt (k + 4) ∣ divAt d := by decide +kernel
    have h2 : ∑ ki ∈ range 4, (if divAt (4 + ki) ∣ divAt di then mobius16 w (4 + ki) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro ki hki
      rw [if_neg (by rw [Nat.add_comm]; exact hzero di h4 ki (mem_range.mp hki))]
    rw [h2, add_zero]; exact mobius16_sum_4 w h4
  · obtain ⟨d, hd, rfl⟩ : ∃ d < 4, di = d + 4 := ⟨di - 4, by omega, by omega⟩
    have hiff1 : ∀ d0 < 4, ∀ k < 4, (divAt k ∣ divAt (d0 + 4) ↔ divAt k ∣ divAt d0) := by decide +kernel
    have hiff2 : ∀ d0 < 4, ∀ k < 4, (divAt (4 + k) ∣ divAt (d0 + 4) ↔ divAt k ∣ divAt d0) := by decide +kernel
    have h1 : ∑ ki ∈ range 4, (if divAt ki ∣ divAt (d + 4) then mobius16 w ki else 0) = w d := by
      rw [mobius16_sum_4 w hd]
      apply Finset.sum_congr rfl; intro ki hki; simp only [hiff1 d hd ki (mem_range.mp hki)]
    have h2 : ∑ ki ∈ range 4, (if divAt (4 + ki) ∣ divAt (d + 4) then mobius16 w (4 + ki) else 0) =
        w (d + 4) - w d := by
      rw [mobius16_sum_4 (fun j => w (j + 4) - w j) hd]
      apply Finset.sum_congr rfl; intro ki hki
      have hki4 := mem_range.mp hki
      simp only [hiff2 d hd ki hki4]; rw [Nat.add_comm 4 ki, mobius16_shift4 w hki4]
    rw [h1, h2]; ring

lemma mobius16_shift8 (w : ℕ → ℤ) {ki : ℕ} (hki : ki < 8) :
    mobius16 w (ki + 8) = mobius16 (fun j => w (j + 8) - w j) ki := by
  interval_cases ki <;> (simp [mobius16]; try ring)

lemma mobius16_sum_16 (w : ℕ → ℤ) {di : ℕ} (hdi : di < 16) :
    w di = ∑ ki ∈ range 16, if divAt ki ∣ divAt di then mobius16 w ki else 0 := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, Finset.sum_range_add]
  by_cases h8 : di < 8
  · have hzero : ∀ d < 8, ∀ k < 8, ¬ divAt (k + 8) ∣ divAt d := by decide +kernel
    have h2 : ∑ ki ∈ range 8, (if divAt (8 + ki) ∣ divAt di then mobius16 w (8 + ki) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro ki hki
      rw [if_neg (by rw [Nat.add_comm]; exact hzero di h8 ki (mem_range.mp hki))]
    rw [h2, add_zero]; exact mobius16_sum_8 w h8
  · obtain ⟨d, hd, rfl⟩ : ∃ d < 8, di = d + 8 := ⟨di - 8, by omega, by omega⟩
    have hiff1 : ∀ d0 < 8, ∀ k < 8, (divAt k ∣ divAt (d0 + 8) ↔ divAt k ∣ divAt d0) := by decide +kernel
    have hiff2 : ∀ d0 < 8, ∀ k < 8, (divAt (8 + k) ∣ divAt (d0 + 8) ↔ divAt k ∣ divAt d0) := by decide +kernel
    have h1 : ∑ ki ∈ range 8, (if divAt ki ∣ divAt (d + 8) then mobius16 w ki else 0) = w d := by
      rw [mobius16_sum_8 w hd]
      apply Finset.sum_congr rfl; intro ki hki; simp only [hiff1 d hd ki (mem_range.mp hki)]
    have h2 : ∑ ki ∈ range 8, (if divAt (8 + ki) ∣ divAt (d + 8) then mobius16 w (8 + ki) else 0) =
        w (d + 8) - w d := by
      rw [mobius16_sum_8 (fun j => w (j + 8) - w j) hd]
      apply Finset.sum_congr rfl; intro ki hki
      have hki8 := mem_range.mp hki
      simp only [hiff2 d hd ki hki8]; rw [Nat.add_comm 8 ki, mobius16_shift8 w hki8]
    rw [h1, h2]; ring

lemma mobius16_sum_eq (w : ℕ → ℤ) {nD di : ℕ} (hD : ValidND nD) (hdi : di < nD) :
    w di = ∑ ki ∈ range nD, if divAt ki ∣ divAt di then mobius16 w ki else 0 := by
  rcases hD with rfl | rfl | rfl
  · exact mobius16_sum_4 w hdi
  · exact mobius16_sum_8 w hdi
  · exact mobius16_sum_16 w hdi

lemma wInt_eq_sum_cInt {C : PCert} (hD : ValidND C.nD) {bi di : ℕ} (hdi : di < C.nD) :
    (wInt C bi di : ℝ) =
      ∑ ki ∈ range C.nD, if divAt ki ∣ divAt di then (cInt C bi ki : ℝ) else 0 := by
  have hZ := mobius16_sum_eq (fun i => (wInt C bi i : ℤ)) hD hdi
  have hR : ((wInt C bi di : ℤ) : ℝ) =
      ((∑ ki ∈ range C.nD, if divAt ki ∣ divAt di then cInt C bi ki else 0 : ℤ) : ℝ) := by
    exact_mod_cast hZ
  rw [Int.cast_natCast, Int.cast_sum] at hR
  simp only [apply_ite (Int.cast (R := ℝ)), Int.cast_zero] at hR
  exact hR

def cTr (C : PCert) (bLim bi ki : ℕ) : ℤ :=
  if bi < bLim then cInt C bi ki else 0

noncomputable def W (C : PCert) (n m : ℕ) : ℝ :=
  if 2 ≤ 2 * n / m ∧ 2 * n / m ≤ C.uMax then
    (wInt C (bandOf (2 * n / m)) (gcdIdxP C.nD m) : ℝ) / ((C.den : ℝ) * (m : ℝ))
  else 0

lemma W_nonneg (C : PCert) (n m : ℕ) : 0 ≤ W C n m := by
  unfold W; split_ifs <;> positivity

def CovProp (C : PCert) : Prop :=
  (∀ gi < C.nD, ∀ u, 2 ≤ u → u ≤ C.uMax →
    C.den * SINV ≤ ∑ j ∈ Icc 1 (u / 2),
      wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) * (SINV / j)) ∧
  (∀ gi < C.nD, ∀ u, C.uMax < u → u ≤ C.uSwHi →
    C.minCovOv ≤ ∑ j ∈ Icc 1 (u / 2),
      (if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0) * (SINV / j))

-- Path A: Direct coverage checker (zero evChunks, for small uSwHi <= 441)
def directCovInner (C : PCert) (gi u : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
      let t := u / (j + 1)
      let wv := if t ≤ C.uMax then
          wInt C (bandOf t) ((gTabP C.nD gi >>> (((j + 1) % pOf C.nD) <<< 2)) &&& 15)
        else 0
      directCovInner C gi u j (acc + wv * (SINV / (j + 1)))

def directCovU (C : PCert) (gi : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | u + 2 =>
      let thresh := if u + 2 ≤ C.uMax then C.den * SINV else C.minCovOv
      if thresh ≤ directCovInner C gi (u + 2) ((u + 2) / 2) 0 then directCovU C gi (u + 1) else false

def directCovOk (C : PCert) : Bool :=
  let rec go : ℕ → Bool
    | 0 => true
    | k + 1 => if directCovU C k C.uSwHi then go k else false
  go C.nD

lemma directCovInner_eq {C : PCert} (hD : ValidND C.nD) {gi : ℕ} (hgi : gi < C.nD)
    (u q acc : ℕ) :
    directCovInner C gi u q acc =
      acc + ∑ j ∈ Icc 1 q,
        (if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0) *
          (SINV / j) := by
  induction q generalizing acc with
  | zero => simp [directCovInner]
  | succ q ih =>
    simp only [directCovInner]
    rw [ih, gTabP_eq_gcdIdxP_mul hD hgi (q + 1), Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    omega

lemma directCovU_sound {C : PCert} (hD : ValidND C.nD) {gi m : ℕ} (hgi : gi < C.nD)
    (h : directCovU C gi m = true) :
    ∀ u, 2 ≤ u → u ≤ m →
      (if u ≤ C.uMax then C.den * SINV else C.minCovOv) ≤
        ∑ j ∈ Icc 1 (u / 2),
          (if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0) *
            (SINV / j) := by
  induction m with
  | zero => intro u h2 hle; omega
  | succ m ih =>
    cases m with
    | zero => intro u h2 hle; omega
    | succ m' =>
      intro u h2 hle
      dsimp only [directCovU] at h
      by_cases hchk : (if m' + 2 ≤ C.uMax then C.den * SINV else C.minCovOv) ≤
          directCovInner C gi (m' + 2) ((m' + 2) / 2) 0
      · rw [if_pos hchk] at h
        by_cases heq : u = m' + 2
        · subst heq
          rw [directCovInner_eq hD hgi, zero_add] at hchk; exact hchk
        · exact ih h u h2 (by omega)
      · rw [if_neg hchk] at h; exact absurd h (by decide)

lemma covProp_of_direct {C : PCert} (hD : ValidND C.nD) (hu : 2 ≤ C.uMax)
    (hsw : C.uMax ≤ C.uSwHi) (h : directCovOk C = true) : CovProp C := by
  have hall : ∀ gi < C.nD, directCovU C gi C.uSwHi = true := by
    unfold directCovOk at h
    have hgo : ∀ k, directCovOk.go C k = true → ∀ gi < k, directCovU C gi C.uSwHi = true := by
      intro k hk; induction k with
      | zero => intro gi hgi; omega
      | succ k ih =>
        unfold directCovOk.go at hk
        split_ifs at hk with h1
        · intro gi hgi
          by_cases heq : gi = k
          · subst heq; exact h1
          · exact ih hk gi (by omega)
    exact hgo C.nD h
  have hbase := fun gi hgi => directCovU_sound hD hgi (hall gi hgi)
  refine ⟨?_, ?_⟩
  · intro gi hgi u hu2 huMax
    have h1 := hbase gi hgi u hu2 (le_trans huMax hsw)
    rw [if_pos huMax] at h1
    have hcong : ∑ j ∈ Icc 1 (u / 2),
        (if u / j ≤ C.uMax then wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) else 0) * (SINV / j) =
        ∑ j ∈ Icc 1 (u / 2),
          wInt C (bandOf (u / j)) (gcdIdxP C.nD (j * divAt gi)) * (SINV / j) := by
      apply Finset.sum_congr rfl; intro j _
      rw [if_pos (le_trans (Nat.div_le_self u j) huMax)]
    linarith
  · intro gi hgi u huGt huHi
    have h1 := hbase gi hgi u (by omega) huHi
    rw [if_neg (by omega : ¬ u ≤ C.uMax)] at h1
    exact h1

-- Path B: Generalized sweep-line coverage (with exit band `bi = nBOf C.uMax`)
def loExt (C : PCert) (bi : ℕ) : ℕ :=
  if bi < nBOf C.uMax then loOf bi else C.uMax + 1

def wExt (C : PCert) (bi di : ℕ) : ℕ :=
  if bi < nBOf C.uMax then wInt C bi di else 0

def wExtPrev (C : PCert) (bi di : ℕ) : ℕ :=
  if bi == 0 then 0 else wExt C (bi - 1) di

def nBExt (C : PCert) : ℕ := nBOf C.uMax + 1

def threshAt (C : PCert) (m : ℕ) : ℕ :=
  if m ≤ C.uMax then C.den * SINV else C.minCovOv

lemma loExt_ge_two (C : PCert) (bi : ℕ) (hu : 2 ≤ C.uMax) : 2 ≤ loExt C bi := by
  unfold loExt; split_ifs
  · exact loOf_ge_two bi
  · omega

lemma loExt_zero (C : PCert) : loExt C 0 = 2 := by
  have hpos : 0 < nBOf C.uMax := by unfold nBOf; omega
  unfold loExt; rw [if_pos hpos]; rfl

lemma loExt_le_uMax_of_lt {C : PCert} (hu : 2 ≤ C.uMax) {bi : ℕ} (hbi : bi < nBOf C.uMax) :
    loExt C bi ≤ C.uMax := by
  unfold loExt; rw [if_pos hbi]
  exact le_trans (loOf_le_hiOf hu hbi) (hiOf_le_uMax C.uMax bi)

def decodeChunk : ℕ → ℕ → List (ℕ × ℕ × Bool)
  | 0, _ => []
  | n + 1, s =>
    let word := s &&& 1048575
    let j := word &&& 2047
    let bi := (word >>> 11) &&& 255
    let chk := (word >>> 19) == 1
    (bi, j, chk) :: decodeChunk n (s >>> 20)

def decodeChunks (cs : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  (cs.map fun p => decodeChunk p.1 p.2).flatten

def expectedCount (C : PCert) : ℕ :=
  (List.range (nBExt C)).foldl (fun acc bi => acc + C.uSwHi / loExt C bi) 0

def stepCheckOne (C : PCert) (st : Bool × ℕ × ℕ × ℕ × Bool × ℕ) (e : ℕ × ℕ × Bool) :
    Bool × ℕ × ℕ × ℕ × Bool × ℕ :=
  let (ok, prevM, prevBi, prevJ, prevChk, cnt) := st
  if !ok then (false, 0, 0, 0, false, 0)
  else
    let (bi, j, chk) := e
    let m := loExt C bi * j
    let valid := decide (bi < nBExt C) && decide (1 ≤ j) && decide (m ≤ C.uSwHi)
    let ord :=
      if prevM == 0 then true
      else if prevM < m then prevChk
      else if prevM == m then (!prevChk) && ((prevBi < bi) || (prevBi == bi && prevJ < j))
      else false
    if !valid || !ord then (false, 0, 0, 0, false, 0)
    else (true, m, bi, j, chk, cnt + 1)


end OMA.Finite542Modular
