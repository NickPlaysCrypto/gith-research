import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Eventual odd blocks cannot explain flatness

For a row repeating up to sign after L steps, the filter 1 - s X^(kL)
leaves a polynomial. For odd L its values at both 1 and -1 are odd.
Two of the odd rows 1, 3, 5 force a repeated factor at the same point.
A bounded sequence cannot have that repeated pole. The proof uses only
integer finite differences and polynomial truncations.
-/

namespace Tails
open PowerSeries
abbrev PS := PowerSeries ℤ
abbrev Poly := Polynomial ℤ

noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PS :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

def Bounded (f : PS) : Prop := ∃ M : ℤ, 0 ≤ M ∧ ∀ i, |coeff i f| ≤ M

lemma boundedMul {f : PS} (b : Bounded f) (p : Poly) : Bounded (↑p * f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu,hpu⟩ := hp
    obtain ⟨v,hv,hqv⟩ := hq
    refine ⟨u+v,add_nonneg hu hv,fun i => ?_⟩
    rw [Polynomial.coe_add,add_mul,map_add]
    exact (abs_add_le _ _).trans (add_le_add (hpu i) (hqv i))
  | monomial n a =>
    obtain ⟨m,hm,h⟩ := b
    refine ⟨|a| * m,mul_nonneg (abs_nonneg _) hm,fun i => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,
      coeff_C_mul,coeff_X_pow_mul',abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split
    · apply h
    · simpa using hm

noncomputable def delta (s : ℤ) (n : ℕ) : Poly :=
  1 - Polynomial.C s * Polynomial.X^n

lemma diff (s : ℤ) (n i : ℕ) (f : PS) :
    coeff i (↑(delta s n) * f : PS) =
      coeff i f - s * (if n ≤ i then coeff (i-n) f else 0) := by
  simp only [delta,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,sub_mul,one_mul,
    mul_assoc,map_sub,coeff_C_mul,coeff_X_pow_mul']

lemma prev (s : ℤ) (i : ℕ) (f : PS) :
    coeff (i+1) (↑(delta s 1) * f : PS) = coeff (i+1) f - s * coeff i f := by
  simp [diff]

lemma finite_of_tail {p : PS} {N : ℕ} (h : ∀ i ≥ N, coeff i p = 0) :
    (↑(trunc N p) : PS) = p := by
  ext i
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · exact (h i (by omega)).symm

/-- If taking two signed first differences gives a polynomial, boundedness
forces the first difference to terminate as well. -/
lemma root_of_double {f : PS} (hb : Bounded f)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (p : Poly)
    (he : (↑p : PS) = ↑(delta s 1) * (↑(delta s 1) * f)) :
    p.eval s = 0 := by
  obtain ⟨M,hM,hb⟩ := hb
  let g : PS := ↑(delta s 1) * f
  have ss : s*s = 1 := by rcases hs with rfl|rfl <;> decide
  have sn : ∀ n : ℕ, |s^n| = 1 := by
    intro n
    rw [abs_pow,show |s|=1 by rcases hs with rfl|rfl <;> decide,one_pow]
  have hg (i : ℕ) (hi : p.natDegree ≤ i) : coeff (i+1) g = s*coeff i g := by
    apply sub_eq_zero.mp
    rw [← prev,show (↑(delta s 1) * g : PS) = ↑p from he.symm, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have zero (i : ℕ) (hi : p.natDegree ≤ i) : coeff i g = 0 := by
    have hstep (n : ℕ) :
        coeff (i+n) g = s^n * coeff i g ∧
        coeff (i+n) f = s^n * (coeff i f + (n:ℤ) * coeff i g) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hk := hg (i+n) (by omega)
        rw [ih.1,← mul_assoc,← pow_succ'] at hk
        refine ⟨hk,?_⟩
        change coeff (i+n+1) (↑(delta s 1) * f : PS) = _ at hk
        rw [prev,ih.2] at hk
        rw [pow_succ'] at hk
        rw [pow_succ', Nat.cast_succ]
        rw [← Nat.add_assoc,sub_eq_iff_eq_add.mp hk]
        ring
    let n := (2*M+1).toNat
    have hn : (n:ℤ) = 2*M+1 := by unfold n; omega
    have h := hb (i+n)
    rw [(hstep n).2, abs_mul, sn, one_mul, abs_le,hn] at h
    have h' := abs_le.mp (hb i)
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hh | hh
    · have hu : coeff i g ≤ -1 := by omega
      nlinarith
    · have hu : 1 ≤ coeff i g := by omega
      nlinarith
  have e : p = delta s 1 * trunc p.natDegree g := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul,finite_of_tail zero]
    exact he
  rw [e,Polynomial.eval_mul]
  simp [delta,ss]

lemma unit_pow {t : ℤ} (ht : t = 1 ∨ t = -1) (n : ℕ) : t^n = 1 ∨ t^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; rcases ih with h|h <;> rw [h] <;> omega

lemma filtered (k L : ℕ) (s : ℤ) (e : ℕ → ℤ) (i : ℕ) :
    coeff i (↑(delta s (k*L)) * signedFactor k e : PS) =
      (if k ∣ i then e (i/k) else 0) -
        s * (if k*L ≤ i then if k ∣ i-k*L then e ((i-k*L)/k) else 0 else 0) := by
  simp only [diff,signedFactor,coeff_mk]

lemma filter_skip {k L : ℕ} {s : ℤ} {e : ℕ → ℤ} (i : ℕ) (hi : ¬ k ∣ i) :
    coeff i (↑(delta s (k*L)) * signedFactor k e : PS) = 0 := by
  rw [filtered,if_neg hi]
  split
  · next h =>
    have hh : ¬ k ∣ i-k*L := fun h' =>
      hi (by simpa [Nat.sub_add_cancel h] using dvd_add h' (dvd_mul_right k L))
    simp [hh]
  · simp

lemma filter_at {k L : ℕ} {s : ℤ} {e : ℕ → ℤ} (hk : 0 < k) (j : ℕ) :
    coeff (k*j) (↑(delta s (k*L)) * signedFactor k e : PS) =
      e j - s * (if L ≤ j then e (j-L) else 0) := by
  rw [filtered, ← Nat.mul_sub_left_distrib]
  simp [Nat.mul_div_cancel_left _ hk, Nat.mul_le_mul_left_iff hk]

lemma odd_eval {k L : ℕ} (hk : 0 < k) (hL : Odd L)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {e : ℕ → ℤ} (he : ∀ j, e j = 1 ∨ e j = -1)
    {N : ℕ} (h : ∀ j ≥ N, e (j+L) = s*e j) :
    ∃ p : Poly, (↑p : PS) = ↑(delta s (k*L)) * signedFactor k e ∧
      ∀ t : ℤ, t = 1 ∨ t = -1 → p.eval t ≠ 0 := by
  let f : PS := ↑(delta s (k*L)) * signedFactor k e
  refine ⟨trunc (k*(N+L)) f, finite_of_tail ?_,?_⟩
  · intro i hi
    by_cases hd : k ∣ i
    · obtain ⟨j,rfl⟩ := hd
      have hj := (Nat.mul_le_mul_left_iff hk).mp hi
      change coeff (k*j) (↑(delta s (k*L)) * signedFactor k e : PS) = 0
      rw [filter_at hk, if_pos (by omega)]
      have hr := h (j-L) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hr
      exact sub_eq_zero.mpr hr
    · exact filter_skip _ hd
  intro t ht
  have aux (m : ℕ) : (trunc (k*m) f).eval t % 2 = (min m L : ℤ) % 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have same : trunc (k*(m+1)) f = trunc (k*m+1) f := by
        ext i
        rw [coeff_trunc,coeff_trunc,Nat.mul_succ]
        by_cases hi : k*m < i ∧ i < k*m+k
        · have hn : ¬ k ∣ i := by
            rintro ⟨u,rfl⟩
            have h1 := (Nat.mul_lt_mul_left hk).mp hi.1
            have h2 := (Nat.mul_lt_mul_left hk).mp (show k*u < k*(m+1) by
              rw [Nat.mul_succ]; exact hi.2)
            omega
          have hh : coeff i f = 0 := filter_skip _ hn
          simp [hh]
        · split_ifs <;> first | rfl | omega
      rw [same,trunc_succ,Polynomial.eval_add,Polynomial.eval_monomial,Int.add_emod,ih]
      have heq : coeff (k*m) f = e m - s * (if L ≤ m then e (m-L) else 0) :=
        filter_at hk m
      rw [heq]
      split
      · rcases he m with a|a <;> rcases he (m-L) with b|b <;>
          rcases unit_pow ht (k*m) with c|c <;> rw [a,b,c] <;> omega
      · rcases he m with a|a <;> rcases unit_pow ht (k*m) with c|c <;> rw [a,c] <;> omega
  have hu := aux (N+L)
  obtain ⟨u,hu'⟩ := hL
  omega

lemma product_eval (I : Finset ℕ) (f : ℕ → PS)
    (h : ∀ i ∈ I, ∃ p : Poly, (↑p : PS) = f i ∧ ∀ t : ℤ, t = 1 ∨ t = -1 → p.eval t ≠ 0) :
    ∃ p : Poly, (↑p : PS) = ∏ i ∈ I, f i ∧ ∀ t : ℤ, t = 1 ∨ t = -1 → p.eval t ≠ 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨p,hp,hp'⟩ := h i (by simp)
    obtain ⟨q,hq,hq'⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨p*q,by rw [Polynomial.coe_mul,hp,hq,Finset.prod_insert hi],fun t ht => ?_⟩
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (hp' t ht) (hq' t ht)

lemma div_delta {s : ℤ} {n : ℕ} (hs : s = 1 ∨ s = -1) (hn : Odd n) :
    delta s 1 ∣ delta s n := by
  have h : s^n = s := by
    rcases hs with rfl|rfl
    · simp
    · exact hn.neg_one_pow
  refine ⟨∑ i ∈ Finset.range n, (Polynomial.C s * Polynomial.X)^i,?_⟩
  unfold delta
  rw [pow_one,← neg_sub (Polynomial.C s * Polynomial.X) 1, neg_mul,mul_geom_sum,
    mul_pow,← map_pow,h,neg_sub]

lemma coeProd (I : Finset ℕ) (f : ℕ → Poly) :
    (↑(∏ i ∈ I, f i) : PS) = ∏ i ∈ I, (↑(f i) : PS) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Polynomial.coe_mul,ih]

/-- A row repeats a signed block of odd length after some finite prefix. -/
def OddTail (e : ℕ → ℤ) : Prop :=
  ∃ L, Odd L ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ N : ℕ, ∀ j ≥ N, e (j+L) = s*e j

lemma collision {s : ℕ → ℤ} (hs : ∀ k ∈ Finset.Icc 1 9, s k = 1 ∨ s k = -1) :
    ∃ i ∈ Finset.Icc 1 9, ∃ j ∈ Finset.Icc 1 9,
      Odd i ∧ Odd j ∧ i ≠ j ∧ s i = s j := by
  by_cases h : s 1 = s 3
  · exact ⟨1,by decide,3,by decide,by decide,by decide,by decide,h⟩
  by_cases h' : s 1 = s 5
  · exact ⟨1,by decide,5,by decide,by decide,by decide,by decide,h'⟩
  have h1 := hs 1 (by decide)
  have h3 := hs 3 (by decide)
  have h5 := hs 5 (by decide)
  exact ⟨3,by decide,5,by decide,by decide,by decide,by decide,by omega⟩

/-- Even independent, arbitrarily late starts and independent choices of odd
block length and sign in every row cannot produce a bounded product. -/
theorem unbounded_odd_tails (a : ℕ → ℕ → ℤ)
    (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (ht : ∀ k ∈ Finset.Icc 1 9, OddTail (a k)) :
    ¬ Bounded (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) := by
  classical
  intro hb
  let I := Finset.Icc 1 9
  have H (k : ℕ) : ∃ L : ℕ, Odd L ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (k ∈ I → ∃ N : ℕ, ∀ j ≥ N, a k (j+L) = s * a k j) := by
    by_cases hk : k ∈ I
    · obtain ⟨L,hL,s,hs,hN⟩ := ht k hk
      exact ⟨L,hL,s,hs,fun _ => hN⟩
    · exact ⟨1,by decide,1,Or.inl rfl,fun h => (hk h).elim⟩
  choose L hL hs using H
  choose s hsgn hn using hs
  let D : ℕ → Poly := fun k => delta (s k) (k * L k)
  let F : ℕ → PS := fun k => signedFactor k (a k)
  have hfin (k : ℕ) (hk : k ∈ I) : ∃ p : Poly, (↑p : PS) = ↑(D k) * F k ∧
      ∀ t : ℤ, t = 1 ∨ t = -1 → p.eval t ≠ 0 := by
    obtain ⟨N,hN⟩ := hn k hk
    exact odd_eval (Finset.mem_Icc.mp hk).1 (hL k) (hsgn k) (ha k) hN
  obtain ⟨p,hp,hp'⟩ := product_eval I (fun k => (↑(D k) : PS) * F k) hfin
  rw [Finset.prod_mul_distrib,← coeProd] at hp
  obtain ⟨i,hi,j,hj,oi,oj,ne,hij⟩ := collision (fun k _ => hsgn k)
  have he : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  obtain ⟨u,hu⟩ : delta (s i) 1 ∣ D i := div_delta (hsgn i) (oi.mul (hL i))
  obtain ⟨v,hv⟩ : delta (s i) 1 ∣ D j := by
    rw [hij]
    exact div_delta (hsgn j) (oj.mul (hL j))
  let q := u * v * ∏ k ∈ (I.erase i).erase j, D k
  have heq : ∏ k ∈ I, D k = delta (s i) 1 * (delta (s i) 1 * q) := by
    rw [← Finset.mul_prod_erase I D hi,← Finset.mul_prod_erase (I.erase i) D he,hu,hv]
    unfold q
    ring
  apply hp' _ (hsgn i)
  apply root_of_double (boundedMul hb q) (hsgn i) p
  rw [hp,heq,Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,mul_assoc]

/-- At least one row of any solution resists every odd block length,
both repetition and sign reversal, arbitrarily far along the row. -/
theorem necessary_tail (a : ℕ → ℕ → ℤ)
    (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (hflat : ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1, 0, 1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 1 9, ∀ L : ℕ, Odd L → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∀ N : ℕ, ∃ j ≥ N, a k (j+L) ≠ s * a k j := by
  classical
  by_contra h
  push Not at h
  apply unbounded_odd_tails a ha
  · intro k hk
    obtain ⟨L,hL,s,hs,N,hN⟩ := h k hk
    exact ⟨L,hL,s,hs,N,hN⟩
  · refine ⟨1,by decide,fun i => ?_⟩
    have hi := hflat (i+9)
    rw [coeff_X_pow_mul] at hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with he|he|he <;> rw [he] <;> decide

#print axioms unbounded_odd_tails
#print axioms necessary_tail
end Tails
