import Series

namespace Window
open PowerSeries

lemma tighter {g : PowerSeries ℤ} {n : ℕ} (hg : Flat g n) (d : ℕ) (hd : d < n) :
    2 * |val g (d+1)| ≤ 3 * base^d := by
  have h : 2 * |val g d| ≤ base^d := by
    cases d with
    | zero => simp
    | succ d =>
      have v := val_bound hg d (by omega)
      have z := mul_le_mul_of_nonneg_right (show 4 ≤ base by decide) (pow_pos pos d).le
      rw [← pow_succ'] at z
      omega
  have hc : |coeff d g| ≤ 1 := by
    have q := hg d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
    rcases q with q|q|q <;> rw [q] <;> decide
  have a := abs_add_le (val g d) (base^d * coeff d g)
  rw [abs_mul,abs_of_pos (pow_pos pos _)] at a
  have b := mul_le_mul_of_nonneg_left hc (pow_pos pos d).le
  rw [mul_one] at b
  rw [val_succ]
  omega

lemma geo_mem {a : Stream} (ha : UnitSigns a) (ks : List ℕ) (n : ℕ)
    (hg : ∀ k ∈ ks, ∀ j, k*j < n → a k j = a k 1 ^ j) :
    pack a n ks ∈ geomRows n ks := by
  induction ks with
  | nil => simp [pack,geomRows]
  | cons k ks ih =>
    have hval : ∀ i ≤ n, val (factors a k) i = geo k (a k 1) i := by
      intro i hi
      induction i with
      | zero => simp [geo]
      | succ i ih =>
        rw [factor_succ, ih (by omega), geo]
        split
        · next hd => rw [hg k (by simp) (i/k) (by rw [Nat.mul_div_cancel' hd]; omega)]
        · rfl
    rw [geomRows,List.mem_flatMap]
    refine ⟨_,ih (fun r hr => hg r (by simp [hr])),?_⟩
    rcases ha k 1 with h|h <;> simp [pack,hval n le_rfl,h]

lemma approx {b p g : ℤ} (hb : 0 < b) (h : 2 * ModCut.distance (base*b) (g*p) ≤ 3*b) :
    2 * ModCut.dist (base*b).natAbs p.natAbs g ≤ 3*b.natAbs := by
  rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul, ModCut.cast_dist (mul_pos pos hb),
    Int.natAbs_of_nonneg hb.le, mul_comm p g]
  exact h

lemma cover_sound {a : Stream} (ha : UnitSigns a) (ks : List ℕ) (roots : List Rows)
    (lo : ℕ) (p : ℤ) (hp : p ≡ product (pack a lo ks) [ZMOD base^lo])
    (hg : Flat (series a (1::ks)) lo)
    (n d : ℕ) (hd : d+n = lo)
    (ok : cover roots (pack a lo ks) p n (base^d) (val (factors a 1) d) = true) :
    pack a lo (1::ks) ∈ roots := by
  induction n generalizing d with
  | zero =>
    have : d = lo := by omega
    subst d
    rw [cover, decide_eq_true_eq] at ok
    exact ok
  | succ n ih =>
    have q := (hp.of_dvd (pow_dvd_pow base (show d+1 ≤ lo by omega))).trans
      (product_mod a ks (by omega) (by omega))
    have r := (q.mul_left (val (factors a 1) (d+1))).trans
      (val_mul (factors a 1) (series a ks) (d+1))
    have eq : val (factors a 1) (d+1) = val (factors a 1) d + base^d * a 1 d := by
      simp [factor_succ]
    have bound := ModCut.distance_le (pow_pos pos _) r
    have h := tighter hg d (by omega)
    change 2 * |val (factors a 1 * series a ks) (d+1)| ≤ _ at h
    have hs := (mul_le_mul_of_nonneg_left bound (show (0:ℤ) ≤ 2 by decide)).trans h
    apply ih (d+1) (by omega)
    rw [cover,Bool.and_eq_true] at ok
    rw [pow_succ',eq] at hs ⊢
    have hs := approx (pow_pos pos d) hs
    rw [Int.natAbs_pow] at hs
    rcases ha 1 d with e|e
    · rw [e,mul_one] at hs ⊢
      simpa [not_lt_of_ge hs] using ok.1
    · rw [e,mul_neg_one,← sub_eq_add_neg] at hs ⊢
      simpa [not_lt_of_ge hs] using ok.2

theorem included {a : Stream} (ha : UnitSigns a) (h0 : a 1 0 = 1)
    (ks : List ℕ) (roots : List Rows) (m : ℕ)
    (hg : Flat (series a (1::ks)) (m+1))
    (hgeo : ∀ k ∈ ks, ∀ j, k*j < m+1 → a k j = a k 1 ^ j)
    (ok : allCovered roots m ks = true) :
    pack a (m+1) (1::ks) ∈ roots := by
  have test := List.all_eq_true.mp ok _ (geo_mem ha ks _ hgeo)
  apply cover_sound ha ks roots (m+1) _ (Int.mod_modEq _ _) hg m 1 (by omega)
  simpa [factor_succ,h0] using test

end Window
