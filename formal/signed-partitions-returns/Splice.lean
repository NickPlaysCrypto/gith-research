import Periods
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Replacing an arbitrary row by an eventually periodic row

The prefix is retained through any specified degree. The new row and output
cycle on a repeated pair of coefficient windows. Only the degree bounds
and the filtered product identity are used in the splicing step.
-/

namespace SignedBlocks
open PowerSeries

noncomputable def loopCoeff (n s : ℕ) (f : PS) (i : ℕ) : ℤ :=
  if i < n ∨ s = 0 ∨ i < s then coeff i f else loopCoeff n s f (i-s)
termination_by i
decreasing_by omega

noncomputable def loopSeries (n s : ℕ) (f : PS) := PowerSeries.mk (loopCoeff n s f)

lemma loop_lt {n s i : ℕ} (f : PS) (hi : i < n) :
    coeff i (loopSeries n s f) = coeff i f := by
  rw [loopSeries,coeff_mk,loopCoeff,if_pos (Or.inl hi)]

lemma loop_ge {n s i : ℕ} (f : PS) (hs : 0 < s) (hn : s ≤ n) (hi : n ≤ i) :
    coeff i (loopSeries n s f) = coeff (i-s) (loopSeries n s f) := by
  rw [loopSeries,coeff_mk,coeff_mk,loopCoeff,if_neg (by omega)]

lemma loop_eq {n s : ℕ} (f : PS) (hs : 0 < s) (hn : s ≤ n) :
    (1-X^s) * loopSeries n s f = (↑(trunc n (f-X^s*f)) : PS) := by
  ext i
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',Polynomial.coeff_coe,coeff_trunc]
  by_cases hi : i < n
  · rw [if_pos hi,loop_lt f hi,loop_lt f (by omega),map_sub,coeff_X_pow_mul']
  · rw [if_neg hi,if_pos (by omega),loop_ge f hs hn (by omega),sub_self]

lemma loop_flat {n s : ℕ} (f : PS) (hs : 0 < s) (hn : s ≤ n)
    (h : ∀ i < n, |coeff i f| ≤ 1) : Flat (loopSeries n s f) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < n
    · rw [loop_lt f hi]; exact h i hi
    · rw [loop_ge f hs hn (by omega)]
      exact ih (i-s) (by omega)

lemma loop_row {n t k : ℕ} {e : ℕ → ℤ}
    (he : ∀ j, e j = 1 ∨ e j = -1) (hk : 0 < k) (ht : 0 < t) (hn : k*t ≤ n) :
    ∃ a : ℕ → ℤ, (∀ j, a j = 1 ∨ a j = -1) ∧
      (∀ j, k*j < n → a j = e j) ∧ EventuallyRepeats a ∧
      loopSeries n (k*t) (signedFactor k e) = signedFactor k a := by
  let f := signedFactor k e
  let g := loopSeries n (k*t) f
  let a := fun j => coeff (k*j) g
  have ha (j) (hj : k*j < n) : a j = e j := by
    unfold a g
    rw [loop_lt f hj]
    simp [f,signedFactor,Nat.mul_div_cancel_left _ hk]
  have hstep (j) (hj : n ≤ k*j) : a j = a (j-t) := by
    unfold a g
    rw [loop_ge f (Nat.mul_pos hk ht) hn hj,Nat.mul_sub_left_distrib]
  refine ⟨a,?_,ha,?_,?_⟩
  · intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : k*j < n
      · rw [ha j hj]; exact he j
      · have hm : t ≤ j := (Nat.mul_le_mul_left_iff hk).mp (by omega)
        rw [hstep j (by omega)]
        exact ih _ (by omega)
  · refine ⟨t,ht,n,fun j hj => ?_⟩
    have hi : n ≤ k*(j+t) := le_trans (by omega : n ≤ j+t)
      (Nat.le_mul_of_pos_left _ hk)
    rw [hstep _ hi,Nat.add_sub_cancel]
  · ext i
    by_cases h : k ∣ i
    · obtain ⟨j,rfl⟩ := h
      conv => rhs; rw [signedFactor,coeff_mk,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hk]
    · rw [show coeff i (signedFactor k a) = 0 by simp [signedFactor,h]]
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases hi : i < n
        · rw [loop_lt _ hi]
          simp [signedFactor,h]
        · have hsub := Nat.dvd_sub_iff_left (by omega : k*t ≤ i) (dvd_mul_right k t)
          have hp := Nat.mul_pos hk ht
          rw [loop_ge _ hp hn (by omega)]
          exact ih _ (by omega) (mt hsub.mp h)

/-- Repeat a pair of matching windows forever. The truncated identity and
the two zero windows guarantee that the new series still multiply correctly. -/
theorem close_window (p q : Poly) (f g h : PS)
    (hp : p ≠ 0) (hf : (↑p : PS)*f = ↑q)
    (n s w : ℕ) (hs : 0 < s) (hn : s ≤ n)
    (pw : p.natDegree < w) (qw : q.natDegree < w)
    (eq : trunc (n+w) ((↑p : PS) * (g-X^s*g)) =
      trunc (n+w) ((↑q : PS) * (h-X^s*h)))
    (zero : ∀ j < w, coeff (n+j) (g-X^s*g) = 0 ∧ coeff (n+j) (h-X^s*h) = 0) :
    f * loopSeries n s h = loopSeries n s g := by
  rw [cut p _ w n pw (fun j hj => (zero j hj).1),
      cut q _ w n qw (fun j hj => (zero j hj).2)] at eq
  have he := congrArg (fun poly : Poly => (↑poly : PS)) eq
  rw [Polynomial.coe_mul,Polynomial.coe_mul,← loop_eq g hs hn,← loop_eq h hs hn,← hf] at he
  have hnz : (↑p : PS) ≠ 0 := by
    intro ez
    apply hp
    apply Polynomial.coe_injective ℤ
    simpa using ez
  have hs' : (1-X^s : PS) ≠ 0 := by
    intro ezt
    have H := congrArg (coeff 0) ezt
    simp [show s ≠ 0 by omega] at H
  apply mul_left_cancel₀ (mul_ne_zero hnz hs')
  calc
    _ = ((↑p : PS)*f)*((1-X^s)*loopSeries n s h) := by ring
    _ = _ := he.symm.trans (by ring)

/-- A solution with a rational cofactor and an arbitrary signed row can
be made eventually periodic in that row while retaining any fixed prefix. -/
theorem periodic_completion (p q : Poly) (f : PS) (hp : p ≠ 0)
    (hf : (↑p : PS)*f = ↑q) (k : ℕ) (hk : 0 < k)
    (e : ℕ → ℤ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (hg : Flat (f * signedFactor k e)) (D : ℕ) :
    ∃ a : ℕ → ℤ, (∀ j, a j = 1 ∨ a j = -1) ∧
      (∀ j, k*j ≤ D → a j = e j) ∧ EventuallyRepeats a ∧
      Flat (f * signedFactor k a) := by
  let h := signedFactor k e
  let g := f*h
  let w := p.natDegree + q.natDegree + 1
  obtain ⟨K,hK⟩ := late_repeats g h hg (flat_factor _ _ he) w k
  obtain ⟨n,t,hn,ht,hK',hz⟩ := hK (D+1+k*K)
  have hle : k*t ≤ n := le_trans (Nat.mul_le_mul_left k hK') (by omega)
  obtain ⟨a,ha,hagree,hper,hrow⟩ := loop_row he hk ht hle
  refine ⟨a,ha,fun j hj => hagree j (by omega),hper,?_⟩
  have hrel : (↑p : PS) * g = ↑q * h := by
    unfold g
    rw [← mul_assoc, hf]
  have hrel' : (↑p : PS) * (g-X^(k*t)*g) = (↑q : PS) * (h-X^(k*t)*h) := by
    calc
      _ = (↑p : PS)*g-X^(k*t)*((↑p : PS)*g) := by ring
      _ = _ := by rw [hrel];ring
  have hw := close_window p q f g h hp hf n (k*t) w (Nat.mul_pos hk ht) hle
    (by unfold w; omega) (by unfold w; omega) (congrArg (trunc (n+w)) hrel') hz
  rw [← hrow,hw]
  exact loop_flat g (Nat.mul_pos hk ht) hle (fun i _ => hg i)

lemma rational_product (a : ℕ → ℕ → ℤ) (S : Finset ℕ)
    (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (hs : ∀ k ∈ S, 0 < k) (hev : ∀ k ∈ S, EventuallyRepeats (a k)) :
    ∃ p q : Poly, p ≠ 0 ∧
      (↑p : PS) * (∏ k ∈ S, signedFactor k (a k)) = ↑q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,one_ne_zero,by simp⟩
  | @insert k S hnot ih =>
    obtain ⟨p,q,hp,hq⟩ := ih (fun i hi => hs i (by simp [hi]))
      (fun i hi => hev i (by simp [hi]))
    obtain ⟨u,v,hu,hv,_⟩ := cleared (hs k (by simp)) (ha k) (hev k (by simp))
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    refine ⟨u*p,v*q,mul_ne_zero hne hp,?_⟩
    rw [Polynomial.coe_mul,Polynomial.coe_mul,Finset.prod_insert hnot,
      mul_mul_mul_comm,hv,hq]

def Good (a : ℕ → ℕ → ℤ) : Prop :=
  (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1, 0, 1} : Set ℤ)

/-- In the branch with at most one non-eventually-periodic row, solutions
with eight pure periods and one eventual period suffice to hit every
attainable finite prefix. Only one row needs to change. -/
theorem normal_form (a : ℕ → ℕ → ℤ) (h : Good a)
    (r : ℕ) (hr : r ∈ Finset.Icc 1 9)
    (hrest : ∀ i ∈ Finset.Icc 1 9, i ≠ r → EventuallyRepeats (a i)) (D : ℕ) :
    ∃ b, Good b ∧ (∀ k j, k*j ≤ D → b k j = a k j) ∧
      (∃ u ∈ Finset.Icc 1 9, EventuallyRepeats (b u) ∧
        ∀ i ∈ Finset.Icc 1 9, i ≠ u → b i = a i ∧ Pure (b i)) := by
  classical
  obtain ⟨ha,h0,hflat⟩ := h
  obtain ⟨u,hu,hpure⟩ := eight_pure a ha h0 hflat r hr hrest
  let S := (Finset.Icc 1 9).erase u
  let F := fun i => signedFactor i (a i)
  let f := ∏ k ∈ S, F k
  have hS (k : ℕ) (hk : k ∈ S) : EventuallyRepeats (a k) := by
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hk
    obtain ⟨L,hL,hj⟩ := hpure k hin hne
    exact ⟨L,hL,0,fun j _ => hj j⟩
  obtain ⟨p,q,hp,hf⟩ := rational_product a S ha
    (fun i hi => (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1) hS
  have hg : Flat (f * signedFactor u (a u)) := by
    have hprod : f * signedFactor u (a u) = ∏ k ∈ Finset.Icc 1 9, F k :=
      Finset.prod_erase_mul _ F hu
    rw [hprod]
    intro i
    have h1 := hflat (i+9)
    rw [coeff_X_pow_mul] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    unfold F
    rcases h1 with eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨e,he,hagree,hper,hg'⟩ := periodic_completion p q f hp hf u
    (Finset.mem_Icc.mp hu).1 (a u) (ha u) hg D
  let b := fun i => if i = u then e else a i
  have hab (i j : ℕ) (hij : i*j ≤ D) : b i j = a i j := by
    by_cases hi : i = u
    · subst i
      simpa [b] using hagree j hij
    · simp [b,hi]
  refine ⟨b,⟨?_,?_,?_⟩,hab,⟨u,hu,by simpa [b] using hper,?_⟩⟩
  · intro k j
    unfold b
    split
    · exact he j
    · exact ha k j
  · intro k
    rw [hab _ _ (by simp),h0]
  · intro m
    have hprod : (∏ k ∈ Finset.Icc 1 9, signedFactor k (b k)) = f * signedFactor u e := by
      rw [← Finset.prod_erase_mul _ _ hu,show b u = e by simp [b]]
      exact congrArg (fun v => v * signedFactor u e) (Finset.prod_congr rfl (fun k hk => by
        have hi := (Finset.mem_erase.mp hk).1
        simp [b,hi,F]))
    rw [hprod,coeff_X_pow_mul']
    split
    · have hlo := abs_le.mp (hg' (m-9))
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      omega
    · simp
  · intro i hi hn
    simpa [b,hn] using hpure i hi hn

#print axioms close_window
#print axioms periodic_completion
#print axioms normal_form
end SignedBlocks
