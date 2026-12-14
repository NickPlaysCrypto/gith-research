import Uniqueness

/-! Evaluation at the formal indicator series via absolute convergence,
Cauchy products and coefficient recovery on an open set. -/
noncomputable section
namespace CountFormal
open CountLaw CountLift CountAxis CountFactory CountOutput MvPowerSeries
open Finset.HasAntidiagonal
open scoped Classical

variable {I J Q Γ : Type} [Fintype I]

def sums (z : I → ℝ) (f : MvPowerSeries I ℝ) (x : ℝ) :=
  HasSum (fun v => coeff v f * mon v z) x

theorem add (z : I → ℝ) {f g : MvPowerSeries I ℝ} {x y : ℝ}
    (hf : sums z f x) (hg : sums z g y) : sums z (f+g) (x+y) := by
  apply (HasSum.add hf hg).congr_fun
  intro v
  rw [map_add,add_mul]

theorem mul (z : I → ℝ) {f g : MvPowerSeries I ℝ} {x y : ℝ}
    (hf : sums z f x) (hg : sums z g y) : sums z (f*g) (x*y) := by
  unfold sums at *
  have both := hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  let d := fun t : (I →₀ ℕ) × (I →₀ ℕ) => t.1+t.2
  apply (both.tsum_fiberwise d).congr_fun
  intro n
  have e : d ⁻¹' {n} = (↑(antidiagonal n) : Set ((I →₀ ℕ) × (I →₀ ℕ))) := by
    ext t
    simp [d,mem_antidiagonal]
  rw [e,Finset.tsum_subtype' (antidiagonal n)
    (fun v => coeff v.1 f * mon v.1 z * (coeff v.2 g * mon v.2 z)),coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have h : t.1+t.2 = n := mem_antidiagonal.mp ht
  rw [← h]
  simp only [mon,Finsupp.coe_add,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  ring

theorem const (z : I → ℝ) (x : ℝ) : sums z (C x) x := by
  unfold sums
  have h := hasSum_single (f := fun v => coeff v (C x) * mon v z)
    0 (fun v hv => by rw [coeff_C,if_neg hv,zero_mul])
  simpa [coeff_C,mon] using h

theorem variableSum (z : I → ℝ) (i : I) : sums z (X i) (z i) := by
  unfold sums
  have h := hasSum_single (f := fun v => coeff v (X i) * mon v z)
    (Finsupp.single i 1) (fun v hv => by rw [coeff_X,if_neg hv,zero_mul])
  have he : mon (Finsupp.single i 1) z = z i := by
    simp [mon,Finsupp.single_apply,apply_ite]
  rw [coeff_X,if_pos rfl,one_mul,he] at h
  exact h

def indicator (a : (I → ℕ) → J) (j : J) : MvPowerSeries I ℝ :=
  fun n => pay j (a n)

theorem represents (a : (I → ℕ) → J) (j : J) (z : I → ℝ) (hz : Good z) :
    sums z (indicator a j) (series a j z) := by
  have sm : Summable (fun v => pay j (a v) * mon v z) := by
    apply ((monGeo z hz).summable.indicator {v | a v = j}).congr
    intro v
    simp [Set.indicator,pay,ite_mul]
  have h := (Finsupp.equivFunOnFinite (α := I) (M := ℕ)).hasSum_iff.mpr sm.hasSum
  unfold sums series
  apply h.congr_fun
  intro v
  rw [coeff_apply]
  rfl

def subst (a : (I → ℕ) → J) (j : J) : Option I → MvPowerSeries I ℝ :=
  fun i => i.elim (indicator a j) X

theorem representsPoly (a : (I → ℕ) → J) (j : J) (z : I → ℝ) (hz : Good z)
    (P : MvPolynomial (Option I) ℝ) :
    sums z (MvPolynomial.aeval (subst a j) P)
      (MvPolynomial.eval (CountGraph.point z (series a j z)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.eval_C,MvPowerSeries.algebraMap_apply]
    exact const z c
  | add p q hp hq =>
    rw [map_add,map_add]
    exact add z hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X]
    apply mul z hp
    cases i with
    | none => exact represents a j z hz
    | some i => exact variableSum z i

theorem formalize (a : (I → ℕ) → J) (j : J)
    (D : Set (I → ℝ)) (hd : D.Nonempty) (ho : IsOpen D) (P : MvPolynomial (Option I) ℝ)
    (h : ∀ z ∈ D, Good z ∧ MvPolynomial.eval (CountGraph.point z (series a j z)) P = 0) :
    MvPolynomial.aeval (subst a j) P = 0 := by
  apply MvPowerSeries.ext
  intro n
  rw [coeff_zero]
  apply CountUnique.unique _ (fun z hz => (representsPoly a j z hz P).summable)
    D hd ho (fun z hz => (h z hz).1) _ n
  intro z hz
  exact (representsPoly a j z (h z hz).1 P).tsum_eq.trans (h z hz).2

/-- The zero-one series of every output fiber satisfies a nonzero polynomial
in the coordinate indeterminates and that formal series. -/
theorem pushdown [Fintype Q] [Fintype Γ] [Fintype J]
    (r : Step Q Γ J) (arm : Q → Γ → Option I)
    (q : Q ⊕ J) (w : List Γ) (j : J) (a : (I → ℕ) → J) (U : Set (I → ℝ))
    (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x)
    (lawful : ∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x)) :
    ∃ P : MvPolynomial (Option I) ℝ, P ≠ 0 ∧ MvPolynomial.aeval (subst a j) P = 0 := by
  obtain ⟨D,P,hd,ho,hp,h⟩ := CountAlgebraic.pushdown r arm q w j a U hu hne hcube lawful
  exact ⟨P,hp,formalize a j D hd ho P h⟩

end CountFormal
