import Series
import ParitySound

namespace Window
open PowerSeries ModCut

lemma fresh {a : Stream} (ha : UnitSigns a) (lo len k : ℕ) :
    Signs (newTerms lo len k) (val (factors a k) (lo+len) - val (factors a k) lo) := by
  induction len with
  | zero => simp [Signs,newTerms]
  | succ len ih =>
    rw [show lo+len.succ = (lo+len)+1 by omega,factor_succ]
    unfold newTerms at *
    rw [List.range'_concat,List.filter_append,List.map_append, one_mul]
    split
    · next h =>
      rw [show ∀ x y z : ℤ, x+y-z = x-z+y by intros; ring]
      apply ih.add
      rcases ha k ((lo+len)/k) with e|e
      · simp [h,Signs,e]
      · simp [h,Signs,e]
    · next h => simpa [h] using ih

/-- Two new terms cannot contribute below twice the first free exponent. -/
lemma linearize {a : Stream} (ha : UnitSigns a) {lo len : ℕ} (hl : 0 < lo) (hw : len ≤ lo)
    (ks : List ℕ) (p : ℤ) :
    ∃ s, Signs (inputs lo len p (pack a lo ks)) s ∧
      p * product (pack a (lo+len) ks) ≡ p * product (pack a lo ks) + s [ZMOD base^(lo+len)] := by
  induction ks generalizing p with
  | nil => exact ⟨0,by simp [pack,inputs,Signs],by simp [pack]⟩
  | cons k ks ih =>
    let x := val (factors a k) lo
    let y := val (factors a k) (lo+len)
    let v := product (pack a lo ks)
    let w := product (pack a (lo+len) ks)
    obtain ⟨s,hs,eq⟩ := ih (p*x)
    have a1 : base^lo ∣ x-y := Int.modEq_iff_dvd.mp (val_stable _ (by omega))
    have a2 : base^lo ∣ v-w := Int.modEq_iff_dvd.mp
      ((product_mod a ks hl (Nat.le_add_right _ len)).trans (product_mod a ks hl le_rfl).symm)
    have cross : base^(lo+len) ∣ p * ((x-y)*(v-w)) := by
      apply dvd_mul_of_dvd_right
      apply dvd_trans (pow_dvd_pow base (show lo+len ≤ lo+lo by omega))
      rw [pow_add]
      exact mul_dvd_mul a1 a2
    refine ⟨(y-x)*(p*v)+s, ((fresh ha lo len k).scale (p*v)).add hs, ?_⟩
    change p*(y*w) ≡ p*(x*v) + ((y-x)*(p*v)+s) [ZMOD base^(lo+len)]
    change p*x*w ≡ p*x*v+s [ZMOD base^(lo+len)] at eq
    rw [Int.modEq_iff_dvd] at eq ⊢
    rw [show p*(x*v)+((y-x)*(p*v)+s)-p*(y*w) = (p*x*v+s-p*x*w) - p*((x-y)*(v-w)) by ring]
    exact dvd_sub eq cross
end Window
