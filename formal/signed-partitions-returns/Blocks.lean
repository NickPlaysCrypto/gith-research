import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Repeated coefficient windows for flat series

Given p G = q H, subtract shifted copies of both series at a repeated
window of pairs of coefficients. The resulting zero window lets us replace
both power series by polynomials, preserving the relation exactly.

The last nonzero coefficients of these polynomials give a bound on the
leading coefficients of p and q. At equality, a signed row on the right
has to repeat from its very first term.
-/

namespace SignedBlocks
open PowerSeries
abbrev PS := PowerSeries ℤ
abbrev Poly := Polynomial ℤ

def Flat (f : PS) : Prop := ∀ i, |coeff i f| ≤ 1

lemma cut (p : Poly) (f : PS) (w n : ℕ) (hp : p.natDegree < w)
    (h : ∀ j < w, coeff (n+j) f = 0) :
    trunc (n+w) ((↑p : PS)*f) = p * trunc n f := by
  have e : trunc (n+w) f = trunc n f := by
    ext i
    rw [coeff_trunc,coeff_trunc]
    by_cases hi : n ≤ i ∧ i < n+w
    · have hz := h (i-n) (by omega)
      rw [Nat.add_sub_of_le hi.1] at hz
      simp [hz]
    · split_ifs <;> first | rfl | omega
  have ht : (trunc n f).natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_trunc, if_neg (by omega)]
  rw [← trunc_mul_trunc, e, ← Polynomial.coe_mul,trunc_coe_eq_self]
  exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)

/-- Compare the last nonzero terms in the polynomial identity. -/
lemma last_diff (p q : Poly) (g h : PS) (hg : Flat g)
    (eq : (↑p : PS)*g = (↑q : PS)*h) {n s w : ℕ}
    (pw : p.natDegree < w) (qw : q.natDegree < w)
    (zero : ∀ j < w, coeff (n+j) (g-X^s*g) = 0 ∧ coeff (n+j) (h-X^s*h) = 0) :
    |q.leadingCoeff| * |(trunc n (h-X^s*h)).leadingCoeff| ≤ 2 * |p.leadingCoeff| := by
  let a := trunc n (g-X^s*g)
  let b := trunc n (h-X^s*h)
  have hpa : p*a = q*b := by
    unfold a b
    rw [← cut p _ w n pw (fun j hj => (zero j hj).1),
        ← cut q _ w n qw (fun j hj => (zero j hj).2)]
    congr 1
    calc
      _ = (↑p : PS)*g - X^s*((↑p : PS)*g) := by ring
      _ = _ := by rw [eq]; ring
  have ha : |a.leadingCoeff| ≤ 2 := by
    rw [← Polynomial.coeff_natDegree]
    generalize a.natDegree = i
    change |(trunc n (g-X^s*g)).coeff i| ≤ 2
    rw [coeff_trunc]
    split
    · rw [map_sub,coeff_X_pow_mul']
      apply (abs_sub _ _).trans
      have h1 := hg i
      split
      · have h2 := hg (i-s)
        omega
      · simp; omega
    · decide
  have he := congrArg (fun r : Poly => |r.leadingCoeff|) hpa
  simp only [Polynomial.leadingCoeff_mul,abs_mul] at he
  change |q.leadingCoeff| * |b.leadingCoeff| ≤ _
  rw [← he,mul_comm]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- Arbitrarily late repeats with a uniformly bounded separation divisible by k. -/
lemma late_repeats (g h : PS) (hg : Flat g) (hh : Flat h) (w k : ℕ) :
    ∃ K : ℕ, ∀ lower : ℕ, ∃ n t : ℕ, lower ≤ n ∧ 0 < t ∧ t ≤ K ∧
      ∀ j < w, coeff (n+j) (g-X^(k*t)*g) = 0 ∧ coeff (n+j) (h-X^(k*t)*h) = 0 := by
  let code (f : PS) (hf : Flat f) (i : ℕ) : Fin 3 :=
    ⟨(coeff i f + 1).toNat, by have := abs_le.mp (hf i); omega⟩
  let block (i : ℕ) (j : Fin w) := (code g hg (i+j.val),code h hh (i+j.val))
  let K := Fintype.card (Fin w → Fin 3 × Fin 3)
  refine ⟨K,fun lower => ?_⟩
  let index := fun i : Fin (K+1) => lower + k*i.val
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => block (index i))
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨u,v,huv,hm⟩ : ∃ u v : Fin (K+1), u.val < v.val ∧ block (index u) = block (index v) := by
    rcases lt_or_gt_of_ne (mt Fin.ext hne) with hl|hl
    · exact ⟨x,y,hl,he⟩
    · exact ⟨y,x,hl,he.symm⟩
  let m := index u
  let n := index v
  let t := v.val-u.val
  have hmn : m + k*t = n := by
    unfold m n t index
    rw [Nat.add_assoc, ← Nat.mul_add,Nat.add_sub_of_le huv.le]
  refine ⟨n,t,Nat.le_add_right _ _, by unfold t;omega,by unfold t;omega,?_⟩
  intro j hj
  have H := congrFun hm ⟨j,hj⟩
  have same (f : PS) (hf : Flat f) (he : code f hf (m+j) = code f hf (n+j)) :
      coeff (n+j) (f-X^(k*t)*f) = 0 := by
    have hc := congrArg Fin.val he
    change (coeff (m+j) f + 1).toNat = (coeff (n+j) f + 1).toNat at hc
    have ha := abs_le.mp (hf (m+j))
    have hb := abs_le.mp (hf (n+j))
    rw [map_sub,coeff_X_pow_mul',if_pos (by omega),show n+j-k*t=m+j by omega]
    omega
  exact ⟨same _ hg (congrArg Prod.fst H),same _ hh (congrArg Prod.snd H)⟩

/-- A flat rational ratio cannot have an arbitrarily large leading numerator.
Neither power series needs a periodicity hypothesis. -/
theorem leading_bound (p q : Poly) (g h : PS) (hg : Flat g) (hh : Flat h)
    (h0 : coeff 0 h = 1) (eq : (↑p : PS)*g = (↑q : PS)*h) :
    |q.leadingCoeff| ≤ 2 * |p.leadingCoeff| := by
  let w := p.natDegree + q.natDegree + 1
  obtain ⟨K,hK⟩ := late_repeats g h hg hh w 1
  obtain ⟨n,s,hn,hs,_,hz⟩ := hK 1
  rw [one_mul] at hz
  let b := trunc n (h-X^s*h)
  have hb : b ≠ 0 := by
    have h1 : b.coeff 0 = 1 := by
      rw [show b = _ from rfl,coeff_trunc,if_pos (show 0 < n from hn),map_sub,h0,
        coeff_X_pow_mul',if_neg (by omega),sub_zero]
    intro h2
    simp [h2] at h1
  have he : |q.leadingCoeff| * |b.leadingCoeff| ≤ 2 * |p.leadingCoeff| :=
    last_diff p q g h hg eq (by unfold w;omega) (by unfold w;omega) hz
  have hb' := Int.one_le_abs (mt Polynomial.leadingCoeff_eq_zero.mp hb)
  nlinarith [abs_nonneg q.leadingCoeff]

noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PS :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

def Pure (e : ℕ → ℤ) : Prop := ∃ L : ℕ, 0 < L ∧ ∀ j, e (j+L) = e j

lemma flat_factor (k : ℕ) (e : ℕ → ℤ) (he : ∀ j, e j = 1 ∨ e j = -1) :
    Flat (signedFactor k e) := by
  intro i
  rw [signedFactor, coeff_mk]
  split
  · rcases he (i/k) with h|h <;> rw [h] <;> decide
  · decide

/-- The leading coefficient obstruction at equality. -/
theorem forced_period (p q : Poly) (g : PS) (hg : Flat g)
    (hp : |p.leadingCoeff| = 1) (hq : 2 ≤ |q.leadingCoeff|)
    (k : ℕ) (hk : 0 < k) (e : ℕ → ℤ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (eq : (↑p : PS)*g = (↑q : PS)*signedFactor k e) : Pure e := by
  classical
  let h := signedFactor k e
  let w := p.natDegree + q.natDegree + 1
  obtain ⟨K,hK⟩ := late_repeats g h hg (flat_factor k e he) w k
  by_contra hbad
  have diffs (t : ℕ) : ∃ j, 0 < t → e (j+t) ≠ e j := by
    by_cases ht : 0 < t
    · by_contra! hn
      exact hbad ⟨t,ht,fun j => (hn j).2⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose f hf using diffs
  let bound := ∑ u ∈ Finset.range (K+1), k*(f u+u)
  obtain ⟨n,t,hn,ht,htK,hz⟩ := hK (bound+1)
  let b := trunc n (h-X^(k*t)*h)
  have ih : k*(f t+t) < n := by
    have hle : k*(f t+t) ≤ bound := Finset.single_le_sum (f := fun u => k*(f u+u))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  have hd : k*t ≤ b.natDegree := by
    have hne : b.coeff (k*(f t+t)) ≠ 0 := by
      change (trunc n (h-X^(k*t)*h)).coeff _ ≠ 0
      rw [coeff_trunc,if_pos ih,Nat.mul_add,map_sub,coeff_X_pow_mul]
      rw [← Nat.mul_add]
      simp [h,signedFactor,Nat.mul_div_cancel_left _ hk,sub_ne_zero.mpr (hf t ht)]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left t (f t))) (Polynomial.le_natDegree_of_ne_zero hne)
  have hunit : |b.leadingCoeff| ≤ 1 := by
    have hdif : |q.leadingCoeff| * |b.leadingCoeff| ≤ 2 * |p.leadingCoeff| :=
      last_diff p q g h hg eq (by unfold w;omega) (by unfold w;omega) hz
    nlinarith [abs_nonneg b.leadingCoeff]
  have hne : b.leadingCoeff ≠ 0 := by
    intro hnz
    have hzero := Polynomial.leadingCoeff_eq_zero.mp hnz
    rw [hzero,Polynomial.natDegree_zero] at hd
    exact (Nat.not_lt_of_ge hd) (Nat.mul_pos hk ht)
  rw [← Polynomial.coeff_natDegree] at hunit hne
  generalize b.natDegree = i at hd hunit hne
  unfold b at hunit hne
  rw [coeff_trunc] at hunit hne
  split at hunit <;> rename_i hi
  · rw [if_pos hi,map_sub,coeff_X_pow_mul',if_pos hd] at hne
    rw [map_sub,coeff_X_pow_mul',if_pos hd] at hunit
    have hdvd : k ∣ i ↔ k ∣ i-k*t := by
      constructor
      · intro hh
        exact Nat.dvd_sub hh (dvd_mul_right k t)
      · intro hh
        simpa [Nat.sub_add_cancel hd] using dvd_add hh (dvd_mul_right k t)
    simp only [h,signedFactor,coeff_mk,hdvd] at hunit hne
    split at hunit <;> rename_i hdiv
    · rw [if_pos hdiv,if_pos hdiv] at hne
      have h1 := he (i/k)
      have h2 := he ((i-k*t)/k)
      have h3 := abs_le.mp hunit
      omega
    · simp [hdiv] at hne
  · simp [hi] at hne

#print axioms leading_bound
#print axioms forced_period
end SignedBlocks
