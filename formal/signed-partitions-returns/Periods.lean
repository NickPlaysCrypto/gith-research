import Blocks

/-!
# Eight eventually periodic rows force eight purely periodic rows

Periods and starting positions may be different in every row. A row that
eventually reverses sign after a fixed length is included by doubling that
length. No hypothesis on the ninth sequence other than its signs is needed.
-/
namespace SignedBlocks
open PowerSeries

def EventuallyRepeats (e : ℕ → ℤ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, ∀ j ≥ N, e (j+L) = e j

noncomputable def filterPoly (n : ℕ) : Poly := 1 - Polynomial.X^n

lemma filter_one {n : ℕ} (hn : 0 < n) : |(filterPoly n).leadingCoeff| = 1 := by
  have he : filterPoly n = -(Polynomial.X^n - Polynomial.C (1 : ℤ)) := by
    simp [filterPoly]
  rw [he, Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_X_pow_sub_C hn]
  decide

lemma filter_coeff (k L : ℕ) (e : ℕ → ℤ) (i : ℕ) :
    coeff i (↑(filterPoly (k*L)) * signedFactor k e : PS) =
      (if k ∣ i then e (i/k) else 0) -
      (if k*L ≤ i then if k ∣ i-k*L then e ((i-k*L)/k) else 0 else 0) := by
  simp only [filterPoly,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,
    Polynomial.coe_X,sub_mul,one_mul,map_sub,coeff_X_pow_mul',signedFactor,coeff_mk]

lemma after_filter {k : ℕ} (hk : 0 < k) (L : ℕ) (e : ℕ → ℤ) (j : ℕ) :
    coeff (k*(j+L)) (↑(filterPoly (k*L)) * signedFactor k e : PS) =
      e (j+L) - e j := by
  rw [filter_coeff,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hk,
      if_pos (Nat.mul_le_mul_left k (Nat.le_add_left _ _)),Nat.mul_add,
      Nat.add_sub_cancel,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hk]

/-- A genuine transient in a sign row costs a factor of two in the
leading coefficient of its cleared numerator. -/
lemma cleared {k : ℕ} (hk : 0 < k) {e : ℕ → ℤ}
    (he : ∀ j, e j = 1 ∨ e j = -1) (h : EventuallyRepeats e) :
    ∃ p q : Poly, |p.leadingCoeff| = 1 ∧
      (↑p : PS) * signedFactor k e = ↑q ∧
      1 ≤ |q.leadingCoeff| ∧ (¬ Pure e → 2 ≤ |q.leadingCoeff|) := by
  obtain ⟨L,hL,N,hN⟩ := h
  let p := filterPoly (k*L)
  let f := (↑p : PS) * signedFactor k e
  let q := trunc (k*(N+L)) f
  have heq : (↑q : PS) = f := by
    ext i
    rw [Polynomial.coeff_coe,coeff_trunc]
    split
    · rfl
    · next hi =>
      have hle : k*(N+L) ≤ i := by omega
      by_cases hd : k ∣ i
      · obtain ⟨j,rfl⟩ := hd
        have hj := (Nat.mul_le_mul_left_iff hk).mp hle
        have ht : j = (j-L)+L := by omega
        rw [ht]
        exact (show coeff (k*(j-L+L)) f = 0 by
          rw [show f = _ from rfl,after_filter hk,hN (j-L) (by omega),sub_self]).symm
      · have hn : ¬ k ∣ i-k*L := by
          intro hh
          have h1 : k*L ≤ i := le_trans (Nat.mul_le_mul_left k (Nat.le_add_left _ _)) hle
          exact hd (by simpa [Nat.sub_add_cancel h1] using dvd_add hh (dvd_mul_right k L))
        simp [f,p,filter_coeff,hd,hn]
  have cf (i : ℕ) : q.coeff i = coeff i f := by rw [← Polynomial.coeff_coe,heq]
  have hne : q ≠ 0 := by
    have h0 : q.coeff 0 = e 0 := by
      rw [cf]
      simp [f,p,filter_coeff,Nat.not_le.mpr (Nat.mul_pos hk hL)]
    intro ez
    have := he 0
    simp [ez] at h0
    omega
  have hn := mt Polynomial.leadingCoeff_eq_zero.mp hne
  refine ⟨p,q,filter_one (Nat.mul_pos hk hL),heq.symm,Int.one_le_abs hn,?_⟩
  intro hnp
  have hex : ∃ j, e (j+L) ≠ e j := by
    by_contra! h1
    exact hnp ⟨L,hL,h1⟩
  obtain ⟨j,hj⟩ := hex
  have hle : k*L ≤ q.natDegree := by
    apply le_trans (Nat.mul_le_mul_left k (Nat.le_add_left L j))
    apply Polynomial.le_natDegree_of_ne_zero
    rw [cf,show f = _ from rfl,after_filter hk]
    exact sub_ne_zero.mpr hj
  rw [← Polynomial.coeff_natDegree,cf] at hn ⊢
  unfold f p at hn ⊢
  rw [filter_coeff,if_pos hle] at hn ⊢
  have hd : k ∣ q.natDegree ↔ k ∣ q.natDegree - k*L := by
    constructor
    · exact fun hh => Nat.dvd_sub hh (dvd_mul_right k L)
    · intro hh
      simpa [Nat.sub_add_cancel hle] using dvd_add hh (dvd_mul_right k L)
  simp only [hd] at hn ⊢
  split at hn <;> rename_i hdiv
  · simp only [if_pos hdiv]
    have hm := he (q.natDegree / k)
    have hl := he ((q.natDegree - k*L)/k)
    rcases hm with hm|hm <;> rcases hl with hl|hl <;> simp [hm,hl] at hn ⊢
  · simp at hn

lemma coeProd (I : Finset ℕ) (p : ℕ → Poly) :
    (↑(∏ i ∈ I, p i) : PS) = ∏ i ∈ I, (↑(p i) : PS) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Polynomial.coe_mul,ih]

lemma lcProd (I : Finset ℕ) (p : ℕ → Poly) :
    |(∏ i ∈ I, p i).leadingCoeff| = ∏ i ∈ I, |(p i).leadingCoeff| := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Polynomial.leadingCoeff_mul,abs_mul,ih]

lemma large_factor {v : ℕ → ℤ} {I : Finset ℕ} (hv : ∀ i ∈ I, 1 ≤ v i)
    {j : ℕ} (hj : j ∈ I) (h : 2 ≤ v j) :
    2 ≤ ∏ i ∈ I, v i := by
  rw [← Finset.mul_prod_erase I v hj]
  have h1 : 1 ≤ ∏ i ∈ I.erase j, v i :=
    Finset.one_le_prod (fun i hi => hv i (Finset.mem_of_mem_erase hi))
  nlinarith

/-- If one row is unrestricted and the rest have some eventual periods,
at most one row of the whole product can fail to repeat from the start.
The exceptional row in the conclusion can differ from the given free row. -/
theorem one_exception (a : ℕ → ℕ → ℤ) (S : Finset ℕ)
    (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hpos : ∀ k ∈ S, 0 < k)
    (hflat : Flat (∏ k ∈ S, signedFactor k (a k)))
    (r : ℕ) (hr : r ∈ S)
    (hrest : ∀ i ∈ S, i ≠ r → EventuallyRepeats (a i)) :
    ∃ u ∈ S, ∀ i ∈ S, i ≠ u → Pure (a i) := by
  classical
  let I := S.erase r
  let F := fun i => signedFactor i (a i)
  let g := ∏ i ∈ S, F i
  have HW (i : ℕ) : ∃ p q : Poly, i ∈ I →
      |p.leadingCoeff| = 1 ∧ (↑p : PS) * F i = ↑q ∧
       1 ≤ |q.leadingCoeff| ∧ (¬Pure (a i) → 2 ≤ |q.leadingCoeff|) := by
    by_cases hi : i ∈ I
    · obtain ⟨hne,hiS⟩ := Finset.mem_erase.mp hi
      obtain ⟨p,q,hpq⟩ := cleared (hpos i hiS) (ha i) (hrest i hiS hne)
      exact ⟨p,q,fun _ => hpq⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose p q W using HW
  let P := ∏ i ∈ I, p i
  let Q := ∏ i ∈ I, q i
  have hp : |P.leadingCoeff| = 1 := by
    unfold P
    rw [lcProd]
    exact Finset.prod_eq_one (fun i hi => (W i hi).1)
  have heq : (↑P : PS) * g = ↑Q * F r := by
    have hg : g = (∏ i ∈ I, F i) * F r := (Finset.prod_erase_mul S F hr).symm
    unfold P Q
    rw [hg, ← mul_assoc, coeProd,coeProd,← Finset.prod_mul_distrib]
    exact congrArg (fun v => v * F r) (Finset.prod_congr rfl fun i hi => (W i hi).2.1)
  have hfr : coeff 0 (F r) = 1 := by simp [F,signedFactor,h0]
  have le := leading_bound P Q g (F r) hflat (flat_factor _ _ (ha r)) hfr heq
  rw [hp,mul_one] at le
  by_cases hall : ∀ i ∈ I, Pure (a i)
  · exact ⟨r,hr,fun i hi hir => hall i (Finset.mem_erase.mpr ⟨hir,hi⟩)⟩
  push Not at hall
  obtain ⟨j,hj,hbad⟩ := hall
  let v := fun i => |(q i).leadingCoeff|
  have hv (i) (hi : i ∈ I) : 1 ≤ v i := (W i hi).2.2.1
  have h2 : 2 ≤ v j := (W j hj).2.2.2 hbad
  have hQ : |Q.leadingCoeff| = ∏ i ∈ I, v i := lcProd I q
  have lower : 2 ≤ |Q.leadingCoeff| := hQ.symm ▸ large_factor hv hj h2
  have pure_r := forced_period P Q g hflat hp lower r (hpos r hr) (a r) (ha r) heq
  refine ⟨j,Finset.mem_of_mem_erase hj,?_⟩
  intro i hi hne
  by_cases hir : i = r
  · exact hir.symm ▸ pure_r
  have hI : i ∈ I := Finset.mem_erase.mpr ⟨hir,hi⟩
  by_contra hn
  have h4 := large_factor (I := I.erase j) (v := v)
    (fun u hu => hv u (Finset.mem_of_mem_erase hu)) (Finset.mem_erase.mpr ⟨hne,hI⟩)
    ((W i hI).2.2.2 hn)
  rw [hQ, ← Finset.mul_prod_erase I v hj] at le
  nlinarith

/-- In the nine-row problem, eight eventually periodic rows imply eight
purely periodic rows. -/
theorem eight_pure (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1, 0, 1} : Set ℤ))
    (r : ℕ) (hr : r ∈ Finset.Icc 1 9)
    (hrest : ∀ i ∈ Finset.Icc 1 9, i ≠ r → EventuallyRepeats (a i)) :
    ∃ u ∈ Finset.Icc 1 9, ∀ i ∈ Finset.Icc 1 9, i ≠ u → Pure (a i) := by
  refine one_exception a _ ha h0 (fun k hk => (Finset.mem_Icc.mp hk).1) ?_ r hr hrest
  intro i
  have h := hflat (i+9)
  rw [coeff_X_pow_mul] at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with e|e|e <;> rw [e] <;> decide

#print axioms one_exception
#print axioms eight_pure
end SignedBlocks
