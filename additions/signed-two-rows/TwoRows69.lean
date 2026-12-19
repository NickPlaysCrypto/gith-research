import Carry69

/-!
# A second deviation is forced by degree 69

The constant term of each factor is +1. Even allowing one arbitrary row,
the other eight cannot all follow their first signs through degree 69.
The shifted coefficient range in the public problem is 0 through 78.
-/
namespace SignedCover
open PowerSeries Cover

noncomputable def rowVal (a : ℕ → ℕ → ℤ) (r k : ℕ) : ℤ :=
  if k = r then 1 else val (signedFactor k (a k)) 70

lemma remove_row {q b : ℕ} {F R V : ℤ}
    (inv : (q : ℤ)*F ≡ V*R [ZMOD 512^70])
    (e : (b : ℤ)*V ≡ 1 [ZMOD 512^70]) :
    ((q*b % modulus : ℕ) : ℤ)*F ≡ R [ZMOD 512^70] := by
  rw [Int.natCast_mod,Int.natCast_mul,modulus_cast]
  refine ((Int.mod_modEq _ _).mul_right F).trans ?_
  rw [mul_comm (q : ℤ),mul_assoc]
  refine (inv.mul_left (b : ℤ)).trans ?_
  rw [← mul_assoc]
  simpa only [one_mul] using e.mul_right R

lemma signs_sound (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1) (r : ℕ)
    (geo : ∀ k ∈ Finset.Icc 1 9, k ≠ r → ∀ j, k*j ≤ 69 → a k j = a k 1 ^ j)
    (G : PS) (flat : ∀ i < 70, coeff i G ∈ ({-1,0,1} : Set ℤ)) (g0 : coeff 0 G = 1)
    (l : List ℕ) (hl : ∀ k ∈ l, k ∈ Finset.Icc 1 9) (q : ℕ) (hq : q < modulus)
    (inv : (q : ℤ)*val G 70 ≡
      (l.map (rowVal a r)).prod * val (signedFactor r (a r)) 70 [ZMOD 512^70]) :
    signs 69 r l q = false := by
  induction l generalizing q with
  | nil =>
    rw [signs]
    apply start (a r) (ha r) (h0 r) G flat g0 hq
    simpa using inv
  | cons k l ih =>
    have hk := hl k (by simp)
    have ht : ∀ i ∈ l, i ∈ Finset.Icc 1 9 := fun i hi => hl i (by simp [hi])
    rw [List.map_cons,List.prod_cons,mul_assoc] at inv
    rw [signs]
    by_cases he : k = r
    · rw [if_pos (beq_iff_eq.mpr he)]
      rw [show rowVal a r k = 1 from if_pos he,one_mul] at inv
      exact ih ht q hq inv
    rw [if_neg (fun h => he (beq_iff_eq.mp h)),Bool.and_eq_false_iff]
    rw [show rowVal a r k = _ from if_neg he] at inv
    obtain ⟨hk1,hk9⟩ := Finset.mem_Icc.mp hk
    have h := geometric_inverse hk1 hk9 (a k) (geo k hk he)
    have hm : 0 < modulus := by decide
    rcases ha k 1 with hs | hs
    · left
      apply ih ht _ (Nat.mod_lt _ hm)
      apply remove_row inv
      have hp : 512^k ≤ modulus := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 70)
      rw [hs,one_mul] at h
      rw [Int.natCast_sub (by omega : 512^k ≤ modulus+1),Int.natCast_add,
          Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      have t := ((padding (show 70 ≤ 70 by decide)).add_right 1).sub_right ((512:ℤ)^k)
      rw [zero_add] at t
      exact (t.mul_right _).trans h
    · right
      apply ih ht _ (Nat.mod_lt _ hm)
      apply remove_row inv
      rw [hs,neg_one_mul,sub_neg_eq_add] at h
      push_cast
      exact h

lemma pack_prod (f : ℕ → PS) (s : Finset ℕ) :
    val (∏ k ∈ s, f k) 70 ≡ ∏ k ∈ s, val (f k) 70 [ZMOD 512^70] := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    simp [val]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk,Finset.prod_insert hk]
    exact (val_mul _ _ _).symm.trans (ih.mul_left _)

lemma initial (a : ℕ → ℕ → ℤ) (r : ℕ) (hr : r ∈ Finset.Icc 1 9) :
    ((1 : ℕ) : ℤ) * val (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) 70 ≡
      (rows.map (rowVal a r)).prod * val (signedFactor r (a r)) 70 [ZMOD 512^70] := by
  have he : ((Finset.Icc 1 9).erase r).prod (rowVal a r) =
      (Finset.Icc 1 9).prod (rowVal a r) :=
    Finset.prod_erase (Finset.Icc 1 9) (f := rowVal a r) (a := r) (by simp [rowVal])
  rw [Nat.cast_one,one_mul, ← List.prod_toFinset _ (by decide : rows.Nodup),
    show rows.toFinset = Finset.Icc 1 9 by decide,
    ← he]
  refine (pack_prod (fun k => signedFactor k (a k)) (Finset.Icc 1 9)).trans ?_
  rw [← Finset.prod_erase_mul _ (fun k => val (signedFactor k (a k)) 70) hr]
  apply Int.ModEq.mul_right
  apply congrArg (fun z : ℤ => z % (512^70))
  refine Finset.prod_congr rfl ?_
  intro k hk
  simp [rowVal,(Finset.mem_erase.mp hk).1]

/-- For every choice of the unrestricted row, another row must deviate. -/
theorem outside_any_row (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m < 79, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) (r : ℕ) (hr : r ∈ Finset.Icc 1 9) :
    ∃ k ∈ Finset.Icc 1 9, k ≠ r ∧ ∃ j, k*j ≤ 69 ∧ a k j ≠ a k 1 ^ j := by
  by_contra hex
  let G := ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)
  have flat : ∀ i < 70, coeff i G ∈ ({-1,0,1} : Set ℤ) := by
    intro i hi
    have h := hflat (i+9) (by omega)
    rw [coeff_X_pow_mul] at h
    exact h
  have g0 : coeff 0 G = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    unfold G
    rw [map_prod]
    apply Finset.prod_eq_one
    intro k _
    rw [← coeff_zero_eq_constantCoeff]
    simp [signedFactor,h0]
  have hl (k : ℕ) : k ∈ rows ↔ k ∈ Finset.Icc 1 9 := by
    rw [← List.mem_toFinset,show rows.toFinset = Finset.Icc 1 9 by decide]
  have t := signs_sound a ha h0 r (fun k hk hne j hj => by
    by_contra hh
    exact hex ⟨k,hk,hne,j,hj,hh⟩) G flat g0 rows
    (fun k => (hl k).mp) 1 (by decide) (initial a r hr)
  have u := List.all_eq_true.mp (show rows.all (fun s => signs 69 s rows 1) = true
    from exhausted) r ((hl r).mpr hr)
  change signs 69 r rows 1 = true at u
  rw [t] at u
  cases u

/-- Flatness through unshifted degree 69 forces two distinct deviations. -/
theorem two_deviations (a : ℕ → ℕ → ℤ) (ha : ∀ k j, a k j = 1 ∨ a k j = -1)
    (h0 : ∀ k, a k 0 = 1)
    (hflat : ∀ m < 79, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) :
    ∃ k ∈ Finset.Icc 1 9, ∃ l ∈ Finset.Icc 1 9, k ≠ l ∧
      (∃ j, k*j ≤ 69 ∧ a k j ≠ a k 1 ^ j) ∧
      (∃ j, l*j ≤ 69 ∧ a l j ≠ a l 1 ^ j) := by
  obtain ⟨k,hk,_,h⟩ := outside_any_row a ha h0 hflat 1 (by decide)
  obtain ⟨l,hl,hne,h'⟩ := outside_any_row a ha h0 hflat k hk
  exact ⟨k,hk,l,hl,Ne.symm hne,h,h'⟩

end SignedCover
