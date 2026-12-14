import Mathlib

namespace SignCertificate

structure Row where
  y : ℤ
  v : ℤ
  r : ℤ
  group : ℕ

def fits (d : Row) (a g : ℝ) : Prop :=
  |(d.y : ℝ) - g - a*d.v| ≤ (d.r : ℝ)

def before (x y : Row) : Prop :=
  x.y + x.r < y.y - y.r ∧ y.v ≤ x.v

instance (x y : Row) : Decidable (before x y) := by
  unfold before
  infer_instance

theorem conflict (x y : Row) (h : before x y) (a g : ℝ) (nonneg : 0 ≤ a)
    (hx : fits x a g) (hy : fits y a g) : False := by
  have v : (y.v : ℝ) ≤ x.v := by exact_mod_cast h.2
  have b : (x.y : ℝ) + x.r < (y.y : ℝ) - y.r := by exact_mod_cast h.1
  unfold fits at hx hy
  linarith only [b, mul_le_mul_of_nonneg_left v nonneg, (abs_le.mp hx).1, (abs_le.mp hy).2]

theorem bound {n k : ℕ} (rows : Fin n → Row)
    (rangeOk : ∀ i, (rows i).group < k)
    (orderOk : ∀ i j, i ≠ j → (rows i).group = (rows j).group →
      before (rows i) (rows j) ∨ before (rows j) (rows i))
    (s : Finset (Fin n)) (a g : ℝ) (nonneg : 0 ≤ a)
    (fit : ∀ i ∈ s, fits (rows i) a g) : s.card ≤ k := by
  let f : Fin n → Fin k := fun i => ⟨(rows i).group, rangeOk i⟩
  have inj : Set.InjOn f s := by
    intro i hi j hj he
    by_contra h
    rcases orderOk i j h (congrArg Fin.val he) with h1 | h2
    · exact conflict _ _ h1 a g nonneg (fit i hi) (fit j hj)
    · exact conflict _ _ h2 a g nonneg (fit j hj) (fit i hi)
  rw [← Finset.card_image_of_injOn inj]
  simpa using (Finset.card_le_univ (s.image f))

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

def s2682 (i : Fin 42) : Row := ([
  ⟨-18317955,7074552,6464331,20⟩,
  ⟨3177985,-18969532,11037057,20⟩,
  ⟨-13598518,8748218,15898536,13⟩,
  ⟨-15382274,5194500,10657440,17⟩,
  ⟨-20663429,5183346,17055096,9⟩,
  ⟨5880510,-13314650,22215036,0⟩,
  ⟨5299036,-17048459,13308333,16⟩,
  ⟨6303579,-17056276,19254720,8⟩,
  ⟨8458227,-18813634,9932244,4⟩,
  ⟨-30763058,18518236,7033491,8⟩,
  ⟨-28755760,13919285,12894270,3⟩,
  ⟨2042694,-13072942,8248206,2⟩,
  ⟨-10332221,-15182473,15281073,18⟩,
  ⟨-4821939,-3668012,8595141,7⟩,
  ⟨-7029573,-3616913,6632640,6⟩,
  ⟨-17050606,2792444,10216797,15⟩,
  ⟨-11921099,2846104,6523521,4⟩,
  ⟨-33421383,19814905,9763194,1⟩,
  ⟨-30206514,18391668,9679518,5⟩,
  ⟨-30772882,18369203,9195666,4⟩,
  ⟨-33290958,18337188,9026940,2⟩,
  ⟨-31075115,17568517,8535402,6⟩,
  ⟨-19762432,17558271,16101285,10⟩,
  ⟨-32056183,17533850,15476010,0⟩,
  ⟨-19113161,17523576,16195785,11⟩,
  ⟨-16642370,4122925,12373281,14⟩,
  ⟨-14538516,2525037,7661529,2⟩,
  ⟨-22358885,2514108,10338312,12⟩,
  ⟨-9073060,-2999809,16400532,19⟩,
  ⟨1832100,-8862165,7341726,15⟩,
  ⟨-3880317,-8872526,12837402,5⟩,
  ⟨-3852584,-8897187,7458324,12⟩,
  ⟨-4325300,-8907551,10365999,3⟩,
  ⟨4084546,-9641399,9060600,1⟩,
  ⟨-4174393,-9665949,8171061,22⟩,
  ⟨1598306,-9676263,9204555,23⟩,
  ⟨-17900938,2875732,8830680,16⟩,
  ⟨-14124057,2929363,9104379,1⟩,
  ⟨-26724253,10289284,12069609,7⟩,
  ⟨-15376122,2357935,8943951,21⟩,
  ⟨4989905,-16326386,6233742,9⟩,
  ⟨8621039,-18300884,9250878,10⟩
  ] : List Row).getD i.val ⟨0,0,0,0⟩

theorem s2682_cap (s : Finset (Fin 42)) (a g : ℝ) (nonneg : 0 ≤ a)
    (h : ∀ i ∈ s, fits (s2682 i) a g) : s.card ≤ 24 := by
  exact bound s2682 (by decide +kernel) (by decide +kernel) s a g nonneg h

theorem s2682_tight : ∃ s : Finset (Fin 42), s.card = 24 ∧
    ∀ i ∈ s, fits (s2682 i) 0 (-7606249) := by
  let s := ([1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 22, 24, 25, 26, 28, 30, 31, 32, 34, 35, 37, 39] : List (Fin 42)).toFinset
  have hz : ∀ i ∈ s, |(s2682 i).y - (-7606249)| ≤ (s2682 i).r := by
    unfold s
    decide +kernel
  refine ⟨s, by unfold s; decide +kernel, ?_⟩
  intro i hi
  have hv := Int.cast_le (R := ℝ) |>.mpr (hz i hi)
  push_cast at hv
  simpa [fits] using hv

theorem s2682_all (i : Fin 42) : fits (s2682 i) (-1) (-14371791) := by
  have hz : ∀ j, |(s2682 j).y - (-14371791) + (s2682 j).v| ≤ (s2682 j).r := by decide +kernel
  have hv := Int.cast_le (R := ℝ) |>.mpr (hz i)
  push_cast at hv
  simpa [fits,sub_eq_add_neg] using hv

def s5472 (i : Fin 16) : Row := ([
  ⟨61758839,-1060300,23155275,9⟩,
  ⟨63448673,-837701,19858197,11⟩,
  ⟨71564056,1065544,30790863,10⟩,
  ⟨63523045,2490012,27163815,8⟩,
  ⟨53259697,5233150,34096410,2⟩,
  ⟨22635801,6772746,30903066,0⟩,
  ⟨66174492,10815774,33470496,5⟩,
  ⟨51659588,11281489,20918433,4⟩,
  ⟨47363281,23979274,26475015,3⟩,
  ⟨64572998,125802,31295376,6⟩,
  ⟨77582146,-24060093,29754171,12⟩,
  ⟨83074112,-24060630,30097314,14⟩,
  ⟨75148575,-18723000,20551005,0⟩,
  ⟨72100418,-14090927,23035299,13⟩,
  ⟨75355209,-14082449,39879243,7⟩,
  ⟨44475807,-13694251,40691208,1⟩
  ] : List Row).getD i.val ⟨0,0,0,0⟩

theorem s5472_cap (s : Finset (Fin 16)) (a g : ℝ) (nonneg : 0 ≤ a)
    (h : ∀ i ∈ s, fits (s5472 i) a g) : s.card ≤ 15 := by
  exact bound s5472 (by decide +kernel) (by decide +kernel) s a g nonneg h

theorem s5472_tight : ∃ s : Finset (Fin 16), s.card = 15 ∧
    ∀ i ∈ s, fits (s5472 i) 0 (52976798) := by
  let s := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15] : List (Fin 16)).toFinset
  have hz : ∀ i ∈ s, |(s5472 i).y - (52976798)| ≤ (s5472 i).r := by
    unfold s
    decide +kernel
  refine ⟨s, by unfold s; decide +kernel, ?_⟩
  intro i hi
  have hv := Int.cast_le (R := ℝ) |>.mpr (hz i hi)
  push_cast at hv
  simpa [fits] using hv

theorem s5472_all (i : Fin 16) : fits (s5472 i) (-1) (44867540) := by
  have hz : ∀ j, |(s5472 j).y - (44867540) + (s5472 j).v| ≤ (s5472 j).r := by decide +kernel
  have hv := Int.cast_le (R := ℝ) |>.mpr (hz i)
  push_cast at hv
  simpa [fits,sub_eq_add_neg] using hv

end SignCertificate
