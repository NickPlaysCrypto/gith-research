import Formal
import DerivativeSpan

/-! Reduce the entire arithmetic obstruction to the zero-one case of the
finite-alphabet support theorem. No version of that theorem is assumed by
the pushdown-to-D-finite implication. -/
noncomputable section
namespace CountDFinite
open CountFormal CountFactory CountLaw CountAxis CountOutput CountDifferential
open scoped Classical
variable {I J Q Γ : Type}

abbrev P (I : Type) := MvPolynomial I ℝ
abbrev S (I : Type) := MvPowerSeries I ℝ
abbrev K (I : Type) := FractionRing (P I)
abbrev E (I : Type) := FractionRing (S I)

theorem coefficients (p : P I) : algebraMap (P I) (S I) p = (p : S I) := by
  rw [MvPowerSeries.algebraMap_apply']
  change MvPowerSeries.map (RingHom.id ℝ) _ = _
  rw [MvPowerSeries.map_id]
  rfl

def embed (I : Type) : P I →+* E I :=
  (algebraMap (S I) (E I)).comp (algebraMap (P I) (S I))

theorem inject (I : Type) : Function.Injective (embed I) := by
  apply (IsFractionRing.injective (S I) (E I)).comp
  intro p q h
  change algebraMap (P I) (S I) p = algebraMap (P I) (S I) q at h
  rw [coefficients,coefficients] at h
  exact MvPolynomial.coe_injective _ _ h

abbrev rational (I : Type) : Algebra (K I) (E I) :=
  (IsFractionRing.lift (K := K I) (inject I)).toAlgebra

def intDer {R : Type} [CommRing R] [Algebra ℝ R] (D : Derivation ℝ R R) :
    Derivation ℤ R R := D.restrictScalars ℤ

def partials (i : I) := intDer (MvPowerSeries.pderiv ℝ i)

/-- Finite-dimensional containment over the rational functions, with all
mixed derivatives taken in the sense of formal multivariate power series. -/
def DFinite (f : S I) : Prop :=
  let _ := rational I
  ∃ V : Submodule (K I) (E I), FiniteDimensional (K I) V ∧
    ∀ w : List I, algebraMap (S I) (E I) (iter partials f w) ∈ V

theorem finiteSpan (f : S I) (h : IsAlgebraic (P I) f) : DFinite f := by
  let _ : IsDomain (S I) := NoZeroDivisors.to_isDomain _
  let _ := (embed I).toAlgebra
  let _ := rational I
  let _ := IsScalarTower.of_algebraMap_eq
    (R := P I) (S := S I) (A := E I) fun _ => rfl
  let _ := IsScalarTower.of_algebraMap_eq
    (R := P I) (S := K I) (A := E I) fun x =>
    (IsFractionRing.lift_algebraMap (K := K I) (inject I) x).symm
  let d := fun i : I => intDer (MvPolynomial.pderiv (R := ℝ) i)
  have agree (i : I) (p : P I) :
      partials i (algebraMap (P I) (S I) p) = algebraMap (P I) (S I) (d i p) := by
    rw [coefficients,coefficients]
    exact MvPowerSeries.pderiv_coe p
  obtain ⟨L,hl,hw⟩ := CountDifferential.finite (K := K I) (E := E I) d partials agree f h
  exact ⟨L.toSubalgebra.toSubmodule,hl,hw⟩

theorem algebraic (a : (I → ℕ) → J) (j : J) (F : P (Option I)) (hn : F ≠ 0)
    (he : MvPolynomial.aeval (subst a j) F = 0) :
    IsAlgebraic (P I) (indicator a j) := by
  let e := MvPolynomial.optionEquivLeft ℝ I
  refine ⟨e F,(map_ne_zero_iff e e.injective).mpr hn,?_⟩
  rw [← he]
  clear hn he
  unfold e
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.optionEquivLeft_C,Polynomial.aeval_C,coefficients,MvPolynomial.coe_C,
      MvPolynomial.aeval_C,MvPowerSeries.algebraMap_apply]
    rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,MvPolynomial.aeval_X]
    cases i with
    | none => rw [MvPolynomial.optionEquivLeft_X_none,Polynomial.aeval_X]; rfl
    | some i =>
      rw [MvPolynomial.optionEquivLeft_X_some,Polynomial.aeval_C,coefficients,MvPolynomial.coe_X]
      rfl

variable [Fintype I] [Fintype Q] [Fintype Γ] [Fintype J]
theorem pushdown (r : Step Q Γ J) (arm : Q → Γ → Option I)
    (q : Q ⊕ J) (w : List Γ) (j : J) (a : (I → ℕ) → J) (U : Set (I → ℝ))
    (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x)
    (lawful : ∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x)) :
    DFinite (indicator a j) := by
  obtain ⟨F,hn,he⟩ := CountFormal.pushdown r arm q w j a U hu hne hcube lawful
  exact finiteSpan _ (algebraic a j F hn he)

/-- Precisely the zero-one support implication still needed from
Bell and Smertnig, Theorem 1.3. This is a proposition, not an axiom. -/
def BinarySupport (A : Type) [Fintype A] : Prop :=
  ∀ f : S A, (∀ n, f n = 0 ∨ f n = 1) → DFinite f →
    IsSemilinearSet {v : A → ℕ | f (Finsupp.equivFunOnFinite.symm v) = 1}

/-- Conditional application of the remaining arithmetic implication to all
labels of a single stack machine. -/
theorem conditional (support : BinarySupport I) (r : Step Q Γ J)
    (arm : Q → Γ → Option I) (q : Q ⊕ J) (w : List Γ) (a : (I → ℕ) → J) (U : Set (I → ℝ))
    (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x)
    (lawful : ∀ j x, x ∈ U → output r arm x q w j = observe a (pay j) (ht x)) :
    (∀ j, IsSemilinearSet {v | a v = j}) ∧ CountResults.BlockLaw a ∧ CountResults.FastLaw a := by
  have sem (j : J) : IsSemilinearSet {v | a v = j} := by
    have df := pushdown r arm q w j a U hu hne hcube (lawful j)
    have bin (n) : indicator a j n = 0 ∨ indicator a j n = 1 := by
      simp only [indicator,pay]
      split <;> simp
    have eq : {v : I → ℕ | indicator a j (Finsupp.equivFunOnFinite.symm v) = 1} =
        {v | a v = j} := by
      ext v
      by_cases e : a v = j <;> simp [indicator,pay,e]
    rw [← eq]
    exact support _ bin df
  exact ⟨sem,CountResults.forward _ sem⟩

end CountDFinite
