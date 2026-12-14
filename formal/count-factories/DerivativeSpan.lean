import Quotient

/-! All iterated derivatives of an algebraic element lie in one finite
extension of the base fraction field, for any family of compatible derivations. -/
noncomputable section
namespace CountDifferential
open scoped Differential IntermediateField Classical

variable {I A B K E : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
  [Algebra A B] [Algebra A E] [Algebra K E] [IsScalarTower A B E] [IsScalarTower A K E]

theorem compatible (d : Derivation ℤ A A) (D : Derivation ℤ B B)
    (h : ∀ u, D (algebraMap A B u) = algebraMap A B (d u)) :
    ∃ (δ : Derivation ℤ K K) (Δ : Derivation ℤ E E),
      (∀ u, Δ (algebraMap B E u) = algebraMap B E (D u)) ∧
      (∀ u, Δ (algebraMap K E u) = algebraMap K E (δ u)) := by
  obtain ⟨δ,hδ⟩ := CountQuotient.extend (E := K) d
  obtain ⟨Δ,hΔ⟩ := CountQuotient.extend (E := E) D
  refine ⟨δ,Δ,hΔ,?_⟩
  have base (t : A) : Δ (algebraMap K E (algebraMap A K t)) =
      algebraMap K E (δ (algebraMap A K t)) := by
    rw [hδ,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B E,IsScalarTower.algebraMap_apply A B E,hΔ,h]
  intro u
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective A u
  have hne : algebraMap A K y ≠ 0 := (IsFractionRing.to_map_eq_zero_iff).not.mpr
    (nonZeroDivisors.ne_zero hy)
  have hm := (eq_div_iff hne).mp he.symm
  have eq := base x
  rw [← hm,map_mul,Derivation.leibniz,Derivation.leibniz,base y,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul] at eq
  exact mul_left_cancel₀ ((map_ne_zero (algebraMap K E)).mpr hne) (add_left_cancel eq)

def iter (D : I → Derivation ℤ B B) (x : B) : List I → B
  | [] => x
  | i::w => D i (iter D x w)

theorem finite [CharZero K] (d : I → Derivation ℤ A A) (D : I → Derivation ℤ B B)
    (h : ∀ i u, D i (algebraMap A B u) = algebraMap A B (d i u))
    (x : B) (hx : IsAlgebraic A x) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧
      ∀ w, algebraMap B E (iter D x w) ∈ L := by
  let u := algebraMap B E x
  have ha : IsAlgebraic K u := by
    obtain ⟨p,hp,he⟩ := hx
    refine ⟨p.map (algebraMap A K),?_,?_⟩
    · exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hp
    · unfold u
      rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algebraMap_apply,he,map_zero]
  let L : IntermediateField K E := K⟮u⟯
  let _ : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  refine ⟨L,inferInstance,?_⟩
  intro w
  induction w with
  | nil => exact IntermediateField.mem_adjoin_simple_self K u
  | cons i w ih =>
    obtain ⟨δ,Δ,he,hk⟩ := compatible (K := K) (E := E) (d i) (D i) (h i)
    let _ : Differential K := ⟨δ⟩
    let _ : Differential E := ⟨Δ⟩
    let _ : DifferentialAlgebra K E := ⟨hk⟩
    let v : L := ⟨algebraMap B E (iter D x w),ih⟩
    rw [iter,← he]
    change (algebraMap L E v)′ ∈ L
    rw [deriv_algebraMap]
    exact (v′).property

end CountDifferential
