import Tight
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Div

/-!
# Early sign changes in the nine-row partition problem

The checker in Tight.lean packs each row as an integer in base 512. Truncation
modulo a power of 512 commutes with multiplication. If all coefficients through
degree d are flat, the product lies within 3·512^d/2 of a multiple of 512^(d+1).
The test is used in just this direction, so residue aliasing cannot exclude a
solution. The first 56 degrees use fixed geometric rows 2–9 and branch in row 1.
From degree 57 on, every row branches at every new multiple.
-/

namespace Partition
open PowerSeries

/-- The signed factor from the mo-151173 statement. -/
noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

noncomputable def val (f : PowerSeries ℤ) (d : ℕ) : ℤ :=
  Polynomial.eval 512 (trunc d f)

lemma val_succ (f : PowerSeries ℤ) (d : ℕ) :
    val f (d+1) = val f d + 512^d * coeff d f := by
  simp [val,trunc_succ, mul_comm]

@[simp] lemma val_zero (f : PowerSeries ℤ) : val f 0 = 0 := by simp [val]

lemma val_stable (f : PowerSeries ℤ) {d n : ℕ} (h : d ≤ n) :
    val f n ≡ val f d [ZMOD 512^d] := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [val_succ]
    apply Int.ModEq.trans _ ih
    rw [Int.modEq_iff_dvd, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _)

/-- Packing is multiplicative up to the requested precision. -/
lemma val_mul (f g : PowerSeries ℤ) (d : ℕ) :
    val f d * val g d ≡ val (f*g) d [ZMOD 512^d] := by
  have hdiv : Polynomial.X^d ∣ trunc d (f*g) - trunc d f * trunc d g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, ← trunc_trunc_mul_trunc, coeff_trunc, if_pos hi,
      ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  rw [Int.modEq_iff_dvd]
  refine ⟨Polynomial.eval 512 q, ?_⟩
  have he := congrArg (Polynomial.eval (512 : ℤ)) hq
  simpa [val] using he

lemma near_of_bound {b y v : ℤ} (h : 2 * |y| < 3 * b)
    (he : v ≡ y [ZMOD 512*b]) : near b v = true := by
  change v % (512*b) = y % (512*b) at he
  simp only [near, he, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy] at h
    rw [Int.emod_eq_of_lt hy (by omega : y < 512*b)]
    omega
  · rw [abs_of_neg (by omega : y < 0)] at h
    have ht : y % (512*b) = y + 512*b := by
      rw [← Int.add_mul_emod_self_right y 1 (512*b), one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [ht]
    omega

lemma bound (p : PowerSeries ℤ) (d : ℕ)
    (hp : ∀ i ≤ d, coeff i p ∈ ({-1,0,1} : Set ℤ)) :
    2 * |val p (d+1)| < 3 * 512^d := by
  have hb : 0 < (512:ℤ)^d := pow_pos (by decide) _
  have h := hp d le_rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  have hh := abs_add_le (val p d) (512^d * coeff d p)
  rw [val_succ,abs_mul,abs_of_pos hb] at *
  have he : |coeff d p| ≤ 1 := by rcases h with h|h|h <;> rw [h] <;> decide
  have ht := mul_le_mul_of_nonneg_left he hb.le
  rw [mul_one] at ht
  suffices 2 * |val p d| < 512^d by omega
  clear hh ht
  induction d with
  | zero => simp
  | succ d ih =>
    have H := hp d (by omega)
    have H' : |coeff d p| ≤ 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at H
      rcases H with HH|HH|HH <;> rw [HH] <;> decide
    have H0 : 0 < (512:ℤ)^d := pow_pos (by decide) _
    have H1 := abs_add_le (val p d) (512^d * coeff d p)
    rw [abs_mul,abs_of_pos H0] at H1
    have H2 := mul_le_mul_of_nonneg_left H' H0.le
    rw [mul_one] at H2
    rw [val_succ,pow_succ]
    have H3 := ih (fun i hi => hp i (by omega)) H0 H H'
    omega

noncomputable def pack (f : ℕ → PowerSeries ℤ) (n : ℕ) (l : List ℕ) : Rows :=
  l.map fun k => (k,val (f k) n)

lemma prodVal_mod (f : ℕ → PowerSeries ℤ) (l : List ℕ) {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) :
    prodVal (pack f n l) ≡ val ((l.map f).prod) d [ZMOD 512^d] := by
  induction l with
  | nil =>
    cases d with
    | zero => omega
    | succ => simp [prodVal,pack,val]
  | cons k l ih =>
    rw [show prodVal (pack f n (k::l)) = val (f k) n * prodVal (pack f n l) by
      simp [pack,prodVal],List.map_cons,List.prod_cons]
    exact ((val_stable (f k) hn).mul ih).trans (val_mul _ _ _)

lemma pack_mem (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (l : List ℕ) (d : ℕ) :
    pack (fun k => signedFactor k (a k)) (d+1) l ∈
      extend d (512^d) (pack (fun k => signedFactor k (a k)) d l) := by
  induction l with
  | nil => simp [pack,extend]
  | cons k l ih =>
    let f := fun k => signedFactor k (a k)
    change (k,val (f k) (d+1)) :: pack f (d+1) l ∈
      extend d (512^d) ((k,val (f k) d) :: pack f d l)
    rw [extend, val_succ, show coeff d (f k) = _ by exact coeff_mk d _]
    split
    · next h =>
      rw [List.mem_flatMap]
      refine ⟨pack f (d+1) l,ih,?_⟩
      rcases ha k (d/k) with e | e <;> simp [e,sub_eq_add_neg]
    · next h =>
      exact List.mem_map.mpr ⟨pack f (d+1) l,ih,by simp⟩

lemma pack_geo (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (l : List ℕ) (hg : ∀ k ∈ l, ∀ j, k*j < 57 → a k j = a k 1 ^ j) :
    pack (fun k => signedFactor k (a k)) 57 l ∈ blocks l := by
  induction l with
  | nil => simp [pack,blocks]
  | cons k l ih =>
    have he : ∀ n ≤ 57, val (signedFactor k (a k)) n = geo k (a k 1) n := by
      intro n hn
      induction n with
      | zero => simp [geo]
      | succ i ih =>
        rw [val_succ,ih (by omega),geo,signedFactor,coeff_mk]
        split
        · next hd =>
          rw [hg k (by simp) (i/k) (by rw [Nat.mul_div_cancel' hd]; omega)]
        · rfl
    rw [blocks,List.mem_flatMap]
    exact ⟨_,ih (fun r hr => hg r (by simp [hr])),by
      rcases ha k 1 with h|h <;> simp [pack,he 57 le_rfl,h]⟩

/-- Every flat extension follows a branch of the unrestricted search. -/
lemma late_sound (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (l : List ℕ) (n d : ℕ)
    (h : ∀ i < d+n, coeff i ((l.map fun k => signedFactor k (a k)).prod) ∈
      ({-1,0,1} : Set ℤ)) :
    late n d (512^d) (pack (fun k => signedFactor k (a k)) d l) = false := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [late]
    apply Bool.eq_false_iff.mpr
    intro hh
    have he := List.all_eq_true.mp hh _ (pack_mem a ha l d)
    have hm := prodVal_mod (fun k => signedFactor k (a k)) l
      (show 0 < d+1 by omega) (le_refl (d+1))
    rw [pow_succ'] at hm
    have hv := near_of_bound (bound _ d (fun i hi => h i (by omega))) hm
    rw [hv, ← pow_succ', ih (d+1) (fun i hi => h i (by omega))] at he
    cases he

/-- The precomputed factors are used only at degrees where they are known. -/
lemma early_sound (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (l : List ℕ) (n d : ℕ) (hd : d+n = 57)
    (h : ∀ i < 74, coeff i (((1::l).map fun k => signedFactor k (a k)).prod) ∈
      ({-1,0,1} : Set ℤ)) :
    let v := pack (fun k => signedFactor k (a k)) 57 l
    early v (prodVal v) n (512^d) (val (signedFactor 1 (a 1)) d) = false := by
  let f := fun k => signedFactor k (a k)
  induction n generalizing d with
  | zero =>
    have hd' : d = 57 := by omega
    subst d
    exact late_sound a ha (1::l) 17 57 h
  | succ n ih =>
    have hm := (Int.ModEq.refl (n := (512:ℤ)^(d+1)) (val (f 1) (d+1))).mul
      (prodVal_mod f l (by omega : 0 < d+1) (by omega : d+1 ≤ 57))
    have hm' := hm.trans (val_mul _ _ _)
    rw [pow_succ'] at hm'
    have hv := near_of_bound (bound _ d (fun i hi => h i (by omega))) hm'
    have ih' := ih (d+1) (by omega)
    have hc : val (f 1) (d+1) = val (f 1) d + 512^d * a 1 d := by
      rw [val_succ]
      simp [f,signedFactor]
    change early (pack f 57 l) _ n _ (val (f 1) (d+1)) = false at ih'
    rw [hc,pow_succ'] at ih'
    rw [hc] at hv
    change early (pack f 57 l) _ (n+1) _ (val (f 1) d) = false
    rw [early]
    dsimp only [f] at hv ih' ⊢
    rcases ha 1 d with hx | hx <;>
      simp only [hx,mul_one,mul_neg, ← sub_eq_add_neg] at hv ih' <;> simp [hv,ih']

/-- Any signing flat through shifted degree 82 has a deviation in rows 2–9
by unshifted degree 56, even with arbitrary signs after that cutoff. -/
theorem deviation56
    (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m < 83, coeff m (X^9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 56 ∧ a k j ≠ a k 1 ^ j := by
  let l : List ℕ := [2,3,4,5,6,7,8,9]
  have hl : ∀ k ∈ l, k ∈ Finset.Icc 2 9 := by decide
  by_contra he
  have hmem := pack_geo a ha l (fun k hk j hj => by
    by_contra hh
    exact he ⟨k,hl k hk,j,by omega,hh⟩)
  have hf := List.all_eq_true.mp done _ hmem
  have hs := early_sound a ha l 56 1 rfl (by
    intro i hi
    have h := hflat (i+9) (by omega)
    rw [coeff_X_pow_mul,show Finset.Icc 1 9 = (1::l).toFinset by decide,
      List.prod_toFinset _ (by decide : (1::l).Nodup)] at h
    exact h)
  have h1 : val (signedFactor 1 (a 1)) 1 = 1 := by
    rw [val_succ]
    simp [signedFactor,h0]
  simp only [pow_one, h1] at hs
  unfold test at hf
  rw [hs] at hf
  cases hf


/-- The conclusion for any solution of the infinite problem. -/
theorem necessary (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1, 0, 1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 2 9, ∃ j, k*j ≤ 56 ∧ a k j ≠ a k 1 ^ j :=
  deviation56 a ha h0 (fun m _ => hflat m)

#print axioms deviation56
#print axioms necessary
end Partition
