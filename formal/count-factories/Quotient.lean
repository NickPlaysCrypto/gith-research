import Mathlib

/-! Extend a derivation from a domain to its fraction field using the quotient rule. -/
noncomputable section
namespace CountQuotient
open scoped Classical
variable {A E : Type} [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]

theorem extend (D : Derivation ℤ A A) :
    ∃ d : Derivation ℤ E E, ∀ a, d (algebraMap A E a) = algebraMap A E (D a) := by
  let f := algebraMap A E
  have inj := IsFractionRing.injective A E
  have rep (z : E) : ∃ x y : A, f y ≠ 0 ∧ z * f y = f x := by
    obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective A z
    have ne : f y ≠ 0 := (map_ne_zero_iff f inj).mpr (nonZeroDivisors.ne_zero hy)
    exact ⟨x,y,ne,(eq_div_iff ne).mp he.symm⟩
  have ex (z : E) : ∃ v : E, ∀ a b : A, z * f b = f a → v * f b + z * f (D b) = f (D a) := by
    obtain ⟨x,y,hy,h⟩ := rep z
    refine ⟨(f (D x) - z * f (D y)) / f y,?_⟩
    intro a b hab
    have eq : x*b = a*y := by
      apply inj
      change f _ = f _
      rw [map_mul,map_mul,← h,← hab]
      ring
    have de := congrArg (fun t => f (D t)) eq
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,← h,← hab] at de
    field_simp
    linear_combination de
  choose d hd using ex
  have emb (a : A) : d (f a) = f (D a) := by simpa using hd (f a) a 1 (by simp)
  have plus (u v : E) : d (u+v) = d u + d v := by
    obtain ⟨a,b,hb,ha⟩ := rep u
    obtain ⟨x,y,hy,hx⟩ := rep v
    have h := hd (u+v) (a*y+x*b) (b*y) (by rw [map_add,map_mul,map_mul,map_mul,← ha,← hx];ring)
    simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,← ha,← hx] at h
    apply mul_right_cancel₀ (mul_ne_zero hb hy)
    linear_combination h - f y * hd u a b ha - f b * hd v x y hx
  let g : E →+ E := ⟨⟨d,by simpa using emb 0⟩,plus⟩
  refine ⟨Derivation.mk' g.toIntLinearMap ?_,emb⟩
  intro u v
  change d (u*v) = u * d v + v * d u
  obtain ⟨a,b,hb,ha⟩ := rep u
  obtain ⟨x,y,hy,hx⟩ := rep v
  have h := hd (u*v) (a*x) (b*y) (by rw [map_mul,map_mul,← ha,← hx];ring)
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,← ha,← hx] at h
  apply mul_right_cancel₀ (mul_ne_zero hb hy)
  linear_combination h - v * f y * hd u a b ha - u * f b * hd v x y hx

end CountQuotient
