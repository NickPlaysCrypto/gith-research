import Mathlib
namespace VelocityRange

abbrev I := Fin 42
abbrev J := Fin 6
def separate (a b : J → I) : Prop :=
  ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j

instance (a b : J → I) : Decidable (separate a b) := by unfold separate; infer_instance

theorem survivor (a b : J → I) (hd : separate a b) (s : Finset I) (hc : 37 ≤ s.card) :
    ∃ i, a i ∈ s ∧ b i ∈ s := by
  by_contra! bad
  let f (i : J) := if a i ∈ s then b i else a i
  have missing (i : J) : f i ∉ s := by
    dsimp [f]
    split
    · exact bad i (by assumption)
    · assumption
  have inj : Function.Injective f := by
    intro i j he
    by_contra h
    obtain ⟨aa, ab, ba, bb⟩ := hd i j h
    dsimp only [f] at he
    split at he <;> split at he <;> contradiction
  have sub : Finset.univ.image f ⊆ sᶜ := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_compl.mpr (missing j)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Finset.card_compl] at count
  norm_num [J,I] at count
  omega

structure Datum where
  obs : ℤ
  pred : ℤ
  width : ℤ

def data (i : I) : Datum := ([
  ⟨-18317955,7074552,6464331⟩,
  ⟨3177985,-18969532,11037057⟩,
  ⟨-13598518,8748218,15898536⟩,
  ⟨-15382274,5194500,10657440⟩,
  ⟨-20663429,5183346,17055096⟩,
  ⟨5880510,-13314650,22215036⟩,
  ⟨5299036,-17048459,13308333⟩,
  ⟨6303579,-17056276,19254720⟩,
  ⟨8458227,-18813634,9932244⟩,
  ⟨-30763058,18518236,7033491⟩,
  ⟨-28755760,13919285,12894270⟩,
  ⟨2042694,-13072942,8248206⟩,
  ⟨-10332221,-15182473,15281073⟩,
  ⟨-4821939,-3668012,8595141⟩,
  ⟨-7029573,-3616913,6632640⟩,
  ⟨-17050606,2792444,10216797⟩,
  ⟨-11921099,2846104,6523521⟩,
  ⟨-33421383,19814905,9763194⟩,
  ⟨-30206514,18391668,9679518⟩,
  ⟨-30772882,18369203,9195666⟩,
  ⟨-33290958,18337188,9026940⟩,
  ⟨-31075115,17568517,8535402⟩,
  ⟨-19762432,17558271,16101285⟩,
  ⟨-32056183,17533850,15476010⟩,
  ⟨-19113161,17523576,16195785⟩,
  ⟨-16642370,4122925,12373281⟩,
  ⟨-14538516,2525037,7661529⟩,
  ⟨-22358885,2514108,10338312⟩,
  ⟨-9073060,-2999809,16400532⟩,
  ⟨1832100,-8862165,7341726⟩,
  ⟨-3880317,-8872526,12837402⟩,
  ⟨-3852584,-8897187,7458324⟩,
  ⟨-4325300,-8907551,10365999⟩,
  ⟨4084546,-9641399,9060600⟩,
  ⟨-4174393,-9665949,8171061⟩,
  ⟨1598306,-9676263,9204555⟩,
  ⟨-17900938,2875732,8830680⟩,
  ⟨-14124057,2929363,9104379⟩,
  ⟨-26724253,10289284,12069609⟩,
  ⟨-15376122,2357935,8943951⟩,
  ⟨4989905,-16326386,6233742⟩,
  ⟨8621039,-18300884,9250878⟩
  ] : List Datum).getD i.val ⟨0,0,0⟩

def fits (a g : ℝ) (i : I) := |(data i).obs - g - a*(data i).pred| ≤ ((data i).width : ℝ)

theorem difference {a g : ℝ} {i j : I} (hi : fits a g i) (hj : fits a g j) :
    ((data i).obs - (data j).obs - (data i).width - (data j).width : ℝ)
        ≤ a*((data i).pred - (data j).pred) ∧
    a*((data i).pred - (data j).pred : ℝ)
        ≤ ((data i).obs - (data j).obs + (data i).width + (data j).width : ℝ) := by
  unfold fits at hi hj
  rw [abs_le] at hi hj
  constructor <;> linarith

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def lowerA (j : J) : I := ([17, 18, 21, 9, 24, 22] : List I).getD j.val 0
def lowerB (j : J) : I := ([12, 40, 1, 34, 41, 8] : List I).getD j.val 0

theorem lower (s : Finset I) (hc : 37 ≤ s.card) (a g : ℝ) (fit : ∀ i ∈ s, fits a g i) :
    a ≥ (-54254188 : ℝ) / 36371905 := by
  have cert : ∀ k : J, 0 < (data (lowerA k)).pred - (data (lowerB k)).pred ∧
      36371905 * ((data (lowerA k)).obs - (data (lowerB k)).obs - (data (lowerA k)).width -
        (data (lowerB k)).width) ≥ -54254188 * ((data (lowerA k)).pred - (data (lowerB k)).pred) := by
    decide +kernel
  obtain ⟨k,h₁,h₂⟩ := survivor lowerA lowerB (by decide +kernel) s hc
  have h := (difference (fit _ h₁) (fit _ h₂)).1
  have hp := Int.cast_lt (R := ℝ) |>.mpr (cert k).1
  have hq := Int.cast_le (R := ℝ) |>.mpr (cert k).2
  push_cast at hp hq
  apply le_of_mul_le_mul_right _ hp
  linarith only [h, hq]

def upperA (j : J) : I := ([17, 21, 9, 20, 19, 27] : List I).getD j.val 0
def upperB (j : J) : I := ([40, 41, 8, 35, 29, 33] : List I).getD j.val 0

theorem upper (s : Finset I) (hc : 37 ≤ s.card) (a g : ℝ) (fit : ∀ i ∈ s, fits a g i) :
    a ≤ (-7044519 : ℝ) / 12155507 := by
  have cert : ∀ k : J, 0 < (data (upperA k)).pred - (data (upperB k)).pred ∧
      12155507 * ((data (upperA k)).obs - (data (upperB k)).obs + (data (upperA k)).width +
        (data (upperB k)).width) ≤ -7044519 * ((data (upperA k)).pred - (data (upperB k)).pred) := by
    decide +kernel
  obtain ⟨k,h₁,h₂⟩ := survivor upperA upperB (by decide +kernel) s hc
  have h := (difference (fit _ h₁) (fit _ h₂)).2
  have hp := Int.cast_lt (R := ℝ) |>.mpr (cert k).1
  have hq := Int.cast_le (R := ℝ) |>.mpr (cert k).2
  push_cast at hp hq
  apply le_of_mul_le_mul_right _ hp
  linarith only [h, hq]

theorem segment (s : Finset I) (a b g f t : ℝ) (p : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i ∈ s, fits a g i) (k : ∀ i ∈ s, fits b f i) :
    ∀ i ∈ s, fits ((1-t)*a+t*b) ((1-t)*g+t*f) i := by
  intro i hi
  have u := h i hi
  have v := k i hi
  unfold fits at u v ⊢
  rw [abs_le] at u v ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left u.1 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left v.1 p.1]
  · linarith only [mul_le_mul_of_nonneg_left u.2 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left v.2 p.1]

theorem center (i : I) : fits (-1) (-10234087) i := by
  have h : ∀ j : I, |(data j).obs + 10234087 + (data j).pred| ≤ (data j).width := by decide +kernel
  have hh := Int.cast_le (R := ℝ) |>.mpr (h i)
  push_cast at hh
  simpa [fits,sub_eq_add_neg] using hh

def leftS : Finset I := Finset.univ \ ([1, 12, 24, 34, 40] : List I).toFinset
theorem left_attains :
    37 ≤ leftS.card ∧ ∀ i ∈ leftS, fits ((-54254188:ℝ)/36371905) ((-351821971881937:ℝ)/36371905) i := by
  constructor
  · decide +kernel
  intro i hi
  have cert : ∀ j : I, j ∈ leftS →
      |36371905*(data j).obs + 351821971881937 + 54254188*(data j).pred| ≤ 36371905*(data j).width := by
    decide +kernel
  have hh := Int.cast_le (R := ℝ) |>.mpr (cert i hi)
  push_cast at hh
  unfold fits
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh]

def rightS : Finset I := Finset.univ \ ([9, 17, 19, 20, 21] : List I).toFinset
theorem right_attains :
    37 ≤ rightS.card ∧ ∀ i ∈ rightS, fits ((-7044519:ℝ)/12155507) ((-128405477671459:ℝ)/12155507) i := by
  constructor
  · decide +kernel
  intro i hi
  have cert : ∀ j : I, j ∈ rightS →
      |12155507*(data j).obs + 128405477671459 + 7044519*(data j).pred| ≤ 12155507*(data j).width := by
    decide +kernel
  have hh := Int.cast_le (R := ℝ) |>.mpr (cert i hi)
  push_cast at hh
  unfold fits
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh]

theorem exact_region (a : ℝ) :
    (∃ (s : Finset I) (g : ℝ), 37 ≤ s.card ∧ ∀ i ∈ s, fits a g i) ↔
    a ∈ Set.Icc ((-54254188:ℝ)/36371905) ((-7044519:ℝ)/12155507) := by
  constructor
  · rintro ⟨s,g,hc,h⟩
    exact ⟨lower s hc a g h, upper s hc a g h⟩
  rintro ⟨hl,hu⟩
  by_cases h : a ≤ -1
  · let t := ((-1:ℝ)-a) * 36371905 / 17882283
    have ht : t ∈ Set.Icc (0:ℝ) 1 := by
      dsimp [t]
      constructor <;> linarith
    have hs := segment leftS _ _ _ _ t ht (fun i _ => center i) left_attains.2
    rw [show (1-t)*(-1) + t*((-54254188:ℝ)/36371905) = a by dsimp [t]; ring] at hs
    exact ⟨leftS, _, left_attains.1, hs⟩
  · let t := (a+1) * 12155507 / 5110988
    have ht : t ∈ Set.Icc (0:ℝ) 1 := by
      dsimp [t]
      constructor <;> linarith
    have hs := segment rightS _ _ _ _ t ht (fun i _ => center i) right_attains.2
    rw [show (1-t)*(-1) + t*((-7044519:ℝ)/12155507) = a by dsimp [t]; ring] at hs
    exact ⟨rightS, _, right_attains.1, hs⟩

end VelocityRange
