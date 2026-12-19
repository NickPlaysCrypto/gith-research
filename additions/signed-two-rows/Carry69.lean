import Packing69
import Cover

/-!
For the remaining n coefficients, the carry c satisfies
  c + window H d n ≡ q * window G d n (mod 512^n).
H is the free row, G the whole product, q the packed clearing denominator.
Only the forward implication from a flat product to a surviving path is used.
-/
namespace SignedCover
open PowerSeries Cover

lemma modulus_cast : (modulus : ℤ) = 512^70 := by
  unfold modulus
  push_cast

lemma padding {n : ℕ} (hn : n ≤ 70) : (modulus : ℤ) ≡ 0 [ZMOD 512^n] := by
  rw [Int.modEq_zero_iff_dvd, modulus_cast]
  exact pow_dvd_pow _ hn

lemma low_digit {n u q : ℕ} {x y g : ℤ}
    (h : (u : ℤ) + 512*x ≡ (q : ℤ) * (g + 512*y) [ZMOD 512^(n+1)]) :
    (u : ℤ) ≡ (q : ℤ)*g [ZMOD 512] := by
  have h' := h.of_dvd (show (512:ℤ) ∣ 512^(n+1) by rw [pow_succ]; exact dvd_mul_left _ _)
  rw [show (q : ℤ) * (g + 512*y) = (q : ℤ)*g + 512*(q*y) by ring] at h'
  simpa only [Int.ModEq,Int.add_mul_emod_self_left] using h'

lemma shift_digit {n u q v : ℕ} {x y g : ℤ}
    (h : (u : ℤ) + 512*x ≡ (q : ℤ) * (g + 512*y) [ZMOD 512^(n+1)])
    (hv : (v : ℤ) ≡ (u : ℤ) - (q : ℤ)*g [ZMOD 512^(n+1)]) :
    ((v / 512 : ℕ) : ℤ) + x ≡ (q : ℤ)*y [ZMOD 512^n] := by
  have dv : (512 : ℤ) ∣ (v : ℤ) := by
    apply Int.modEq_zero_iff_dvd.mp
    refine (hv.of_dvd (by rw [pow_succ]; exact dvd_mul_left _ _)).trans ?_
    simpa using (low_digit h).sub_right ((q : ℤ)*g)
  have t : (v : ℤ) + 512*x ≡ (q : ℤ)*(g + 512*y) - (q : ℤ)*g [ZMOD 512^(n+1)] := (hv.add_right (512*x)).trans (by
    rw [sub_add_eq_add_sub]
    exact h.sub_right ((q : ℤ)*g))
  apply Int.ModEq.mul_left_cancel' (show (512 : ℤ) ≠ 0 by decide)
  rw [← pow_succ',mul_add,Int.natCast_ediv,Nat.cast_ofNat,Int.mul_ediv_cancel' dv]
  rw [show (q : ℤ) * (g + 512*y) - (q : ℤ)*g = 512*(q*y) by ring] at t
  exact t

lemma consume {n u q : ℕ} {x y g : ℤ}
    (hn : n+1 ≤ 70) (hq : q < modulus) (hq1 : (q : ℤ) ≡ 1 [ZMOD 512])
    (hg : g = -1 ∨ g = 0 ∨ g = 1)
    (h : (u : ℤ) + 512*x ≡ (q : ℤ) * (g + 512*y) [ZMOD 512^(n+1)])
    (next : ℕ → Bool)
    (ih : ∀ c : ℕ, (c : ℤ) + x ≡ (q : ℤ)*y [ZMOD 512^n] → next c = false) :
    (if u % 512 == 0 then next (u / 512)
     else if u % 512 == 1 then next ((u + modulus - q) / 512)
     else if u % 512 == 511 then next ((u+q) / 512)
     else true) = false := by
  have hd := (low_digit h).trans (hq1.mul_right g)
  rw [one_mul] at hd
  change (u : ℤ) % 512 = g % 512 at hd
  rcases hg with rfl | rfl | rfl
  · rw [show u % 512 = 511 by omega]
    change next ((u+q)/512) = false
    apply ih
    apply shift_digit h
    simp
  · rw [show u % 512 = 0 by omega]
    change next (u/512) = false
    exact ih _ (shift_digit h (by simp))
  · rw [show u % 512 = 1 by omega]
    change next ((u+modulus-q)/512) = false
    apply ih
    apply shift_digit h
    rw [Int.natCast_sub (by omega : q ≤ u + modulus),Int.natCast_add,mul_one]
    simpa only [add_zero] using ((padding hn).add_left (u : ℤ)).sub_right (q : ℤ)

lemma reject_sound {r q : ℕ} (a : ℕ → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1)
    (G : PS) (flat : ∀ i < 70, coeff i G ∈ ({-1,0,1} : Set ℤ))
    (hq : q < modulus) (hq1 : (q : ℤ) ≡ 1 [ZMOD 512])
    (n d c : ℕ) (hd : d+n ≤ 70)
    (inv : (c : ℤ) + window (signedFactor r a) d n ≡
      (q : ℤ) * window G d n [ZMOD 512^n]) :
    reject r q n d c = false := by
  induction n generalizing d c with
  | zero => rfl
  | succ n ih =>
    rw [window,window,← add_assoc] at inv
    have hg := flat d (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have step (u : ℕ)
        (hu : (u : ℤ) ≡ c + coeff d (signedFactor r a) [ZMOD 512^(n+1)]) :=
      consume (by omega : n+1 ≤ 70) hq hq1 hg
        ((hu.add_right _).trans inv) (reject r q n (d+1))
        (fun z hz => ih (d+1) z (by omega) hz)
    rw [reject]
    by_cases h : r ∣ d
    · rw [if_pos (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))]
      rcases ha (d/r) with he | he
      · rw [Bool.and_eq_false_iff]
        left
        apply step
        simp [signedFactor,h,he]
      · rw [Bool.and_eq_false_iff]
        right
        apply step
        have hm : 0 < modulus := by decide
        rw [Int.natCast_sub (by omega : 1 ≤ c + modulus),Int.natCast_add,
          signedFactor,coeff_mk,if_pos h,he]
        simpa only [add_zero,sub_eq_add_neg,Nat.cast_one] using
          ((padding (by omega : n+1 ≤ 70)).add_left (c : ℤ)).sub_right 1
    · rw [if_neg (fun hh => h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hh)))]
      apply step
      simp [signedFactor,h]

lemma start {r q : ℕ} (a : ℕ → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1) (h0 : a 0 = 1)
    (G : PS) (flat : ∀ i < 70, coeff i G ∈ ({-1,0,1} : Set ℤ)) (g0 : coeff 0 G = 1)
    (hq : q < modulus)
    (h : (q : ℤ) * val G 70 ≡ val (signedFactor r a) 70 [ZMOD 512^70]) :
    reject r q 69 1 ((modulus+1-q)/512) = false := by
  have f0 : coeff 0 (signedFactor r a) = 1 := by simp [signedFactor,h0]
  rw [packed,packed,show 70 = 69+1 by rfl,window,window.eq_2 (signedFactor r a),f0,g0] at h
  have hin : ((1 : ℕ) : ℤ) + 512*window (signedFactor r a) 1 69 ≡
      (q : ℤ)*(1 + 512*window G 1 69) [ZMOD 512^(69+1)] := by simpa using h.symm
  have h1 : (q : ℤ) ≡ 1 [ZMOD 512] := by simpa using (low_digit hin).symm
  apply reject_sound a ha G flat hq h1 _ _ _ (by decide)
  apply shift_digit hin
  rw [Int.natCast_sub (by omega : q ≤ modulus+1),Int.natCast_add,mul_one]
  simpa only [zero_add] using ((padding (show 69+1 ≤ 70 by decide)).add_right
    ((1 : ℕ) : ℤ)).sub_right (q : ℤ)

end SignedCover
