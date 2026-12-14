import Splice

/-!
# A sufficient finite return for the nine-row problem

For a rational product of the other eight rows, it suffices to find the
same finite window of output coefficients and free-row coefficients twice.
The return distance must be a multiple of the free row's part size.
-/

namespace SignedBlocks
open PowerSeries

theorem finite_return (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (r : ℕ) (hr : r ∈ Finset.Icc 1 9)
    (p q : Poly) (hp : p ≠ 0)
    (hco : (↑p : PS) * (∏ k ∈ (Finset.Icc 1 9).erase r, signedFactor k (a k)) = ↑q)
    (m t w : ℕ) (ht : 0 < t) (pw : p.natDegree < w) (qw : q.natDegree < w)
    (hflat : ∀ i < m+r*t, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1)
    (hmatch : ∀ j < w,
      coeff (m+r*t+j) (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) =
        coeff (m+j) (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∧
      coeff (m+r*t+j) (signedFactor r (a r)) = coeff (m+j) (signedFactor r (a r))) :
    ∃ b, Good b ∧ (∀ k, k ≠ r → b k = a k) ∧ EventuallyRepeats (b r) ∧
      ∀ j, r*j < m+r*t → b r j = a r j := by
  let F := fun k => signedFactor k (a k)
  let g := ∏ k ∈ Finset.Icc 1 9, F k
  let f := ∏ k ∈ (Finset.Icc 1 9).erase r, F k
  let h := F r
  have hk : 0 < r := (Finset.mem_Icc.mp hr).1
  have hs := Nat.mul_pos hk ht
  have hn : r*t ≤ m+r*t := by omega
  have e : (↑p : PS)*g = (↑q : PS)*h := by
    rw [show g = f*h from (Finset.prod_erase_mul _ F hr).symm,← mul_assoc]
    exact congrArg (fun v => v*h) hco
  have rel : (↑p : PS)*(g-X^(r*t)*g) = (↑q : PS)*(h-X^(r*t)*h) := by
    calc
      _ = (↑p : PS)*g-X^(r*t)*((↑p : PS)*g) := by ring
      _ = _ := by rw [e]; ring
  have hmatch' (j) (hj : j < w) : coeff (m+r*t+j) (g-X^(r*t)*g) = 0 ∧
      coeff (m+r*t+j) (h-X^(r*t)*h) = 0 := by
    rw [map_sub,map_sub,coeff_X_pow_mul',coeff_X_pow_mul',if_pos (by omega),
      if_pos (by omega),show m+r*t+j-r*t = m+j by omega]
    exact ⟨sub_eq_zero.mpr (hmatch j hj).1,sub_eq_zero.mpr (hmatch j hj).2⟩
  have loop := close_window p q f g h hp hco (m+r*t) (r*t) w hs hn pw qw
    (congrArg (trunc (m+r*t+w)) rel) hmatch'
  obtain ⟨u,hu,he,hper,hrow⟩ := loop_row (ha r) hk ht hn
  let b := fun k => if k = r then u else a k
  have hb : b r = u := by simp [b]
  refine ⟨b,⟨?_,?_,?_⟩,fun k hne => by simp [b,hne],hb.symm ▸ hper,?_⟩
  · intro k j
    unfold b
    split
    · exact hu j
    · exact ha k j
  · intro k
    by_cases hkr : k = r
    · subst k
      rw [hb,he 0 (by simp;omega),h0]
    · simp [b,hkr,h0]
  · intro i
    have hbprod : (∏ k ∈ Finset.Icc 1 9, signedFactor k (b k)) = loopSeries (m+r*t) (r*t) g := by
      rw [← Finset.prod_erase_mul _ _ hr,hb,← hrow,← loop]
      exact congrArg (fun v => v * loopSeries (m+r*t) (r*t) h)
        (Finset.prod_congr rfl (fun k hkm => by
          have hne := (Finset.mem_erase.mp hkm).1
          simp [b,hne,F]))
    rw [hbprod,coeff_X_pow_mul']
    split
    · have hv := abs_le.mp (loop_flat g hs hn hflat (i-9))
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      omega
    · simp
  · rw [hb]
    exact he

#print axioms finite_return
end SignedBlocks
