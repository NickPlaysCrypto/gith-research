import Prefix
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div

namespace Window
open PowerSeries
open ModCut

noncomputable def signedFactor (k : ℕ) (a : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => if k ∣ i then a (i/k) else 0

abbrev Stream := ℕ → ℕ → ℤ

noncomputable def factors (a : Stream) (k : ℕ) := signedFactor k (a k)
noncomputable def series (a : Stream) (ks : List ℕ) := (ks.map (factors a)).prod
def UnitSigns (a : Stream) := ∀ k j, a k j = 1 ∨ a k j = -1
def Flat (g : PowerSeries ℤ) (n : ℕ) :=
  ∀ i < n, coeff i g ∈ ({-1,0,1} : Set ℤ)

noncomputable def val (f : PowerSeries ℤ) (d : ℕ) : ℤ :=
  Polynomial.eval base (trunc d f)

lemma val_succ (f : PowerSeries ℤ) (d : ℕ) :
    val f (d+1) = val f d + base^d * coeff d f := by
  simp [val,trunc_succ, mul_comm]

@[simp] lemma val_zero (f : PowerSeries ℤ) : val f 0 = 0 := by simp [val]

lemma val_stable (f : PowerSeries ℤ) {d n : ℕ} (h : d ≤ n) :
    val f n ≡ val f d [ZMOD base^d] := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [val_succ]
    apply Int.ModEq.trans _ ih
    rw [Int.modEq_iff_dvd, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _)

lemma val_mul (f g : PowerSeries ℤ) (d : ℕ) :
    val f d * val g d ≡ val (f*g) d [ZMOD base^d] := by
  have hdiv : Polynomial.X^d ∣ trunc d (f*g) - trunc d f * trunc d g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, ← trunc_trunc_mul_trunc, coeff_trunc, if_pos hi,
      ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  rw [Int.modEq_iff_dvd]
  refine ⟨Polynomial.eval base q, ?_⟩
  have he := congrArg (Polynomial.eval base) hq
  simpa [val] using he

noncomputable def pack (a : Stream) (n : ℕ) (ks : List ℕ) : Rows :=
  ks.map fun k => (k,val (factors a k) n)

lemma product_mod (a : Stream) (ks : List ℕ) {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) :
    product (pack a n ks) ≡ val (series a ks) d [ZMOD base^d] := by
  induction ks with
  | nil =>
    cases d with
    | zero => omega
    | succ => simp [product,pack,val,series]
  | cons k ks ih =>
    change val (factors a k) n * product (pack a n ks) ≡
      val (factors a k * series a ks) d [ZMOD base^d]
    exact ((val_stable _ hn).mul ih).trans (val_mul _ _ _)

lemma pos : 0 < base := by decide

lemma val_bound {g : PowerSeries ℤ} {n : ℕ} (hg : Flat g n) (d : ℕ) (hd : d < n) :
    |val g (d+1)| ≤ 2 * base^d := by
  have u (i : ℕ) (hi : i < n) : |coeff i g| ≤ 1 := by
    have h := hg i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h|h <;> rw [h] <;> decide
  induction d with
  | zero =>
    rw [val_succ,val_zero,zero_add,pow_zero,one_mul,mul_one]
    exact (u 0 hd).trans (by decide)
  | succ d ih =>
    rw [val_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (pow_pos pos _)]
    have h := mul_le_mul_of_nonneg_left (u _ hd) (pow_pos pos (d+1)).le
    rw [mul_one] at h
    have h2 := mul_le_mul_of_nonneg_right (show 2 ≤ base by decide) (pow_pos pos d).le
    rw [← pow_succ'] at h2
    have h3 := ih (by omega)
    omega

lemma factor_succ (a : Stream) (k i : ℕ) :
    val (factors a k) (i+1) = val (factors a k) i +
      if k ∣ i then base^i * a k (i/k) else 0 := by
  rw [val_succ]
  simp only [factors,signedFactor,coeff_mk]
  split <;> simp
end Window
