import Eliminate

/-! A raw pushdown sampler on any nonempty open input region forces a genuine
algebraic relation on a nonempty open set of geometric parameters. -/
noncomputable section
namespace CountAlgebraic
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers CountOutput CountProject CountLift CountLaw CountFactory CountAxis
open CountGraph MvPolynomial
open scoped Classical

variable {A I Q J Γ : Type}

def poly (v : ℕ → MvPolynomial A ℝ) : Term → MvPolynomial A ℝ
  | .var i => v i
  | .const k => k
  | .add t s => poly v t + poly v s
  | .mul t s => poly v t * poly v s
  | .neg t => -poly v t

def env (v : ℕ → MvPolynomial A ℝ) (x : A → ℝ) : Env := fun i => eval x (v i)

theorem value (v : ℕ → MvPolynomial A ℝ) (x : A → ℝ) (t : Term) :
    eval x (poly v t) = t.eval (env v x) := by
  induction t <;> simp_all [poly,Term.eval,env]

theorem tests (v : ℕ → MvPolynomial A ℝ) (φ : Formula) (hq : φ.IsQF) :
    ∃ S : Finset (MvPolynomial A ℝ), ∀ x y : A → ℝ,
      (∀ p ∈ S, polarity (eval x p) = polarity (eval y p)) →
      (φ.Holds (env v x) ↔ φ.Holds (env v y)) := by
  induction φ with
  | fals => exact ⟨∅,fun _ _ _ => Iff.rfl⟩
  | all => exact False.elim hq
  | lt t u =>
    refine ⟨{poly v t - poly v u},?_⟩
    intro x y h
    have e := congrArg Prod.fst (h _ (Finset.mem_singleton_self _))
    simpa only [polarity,map_sub,value,decide_eq_decide,sub_neg,Formula.Holds] using e
  | eq t u =>
    refine ⟨{poly v t - poly v u},?_⟩
    intro x y h
    have e := h _ (Finset.mem_singleton_self _)
    simp only [polarity,map_sub,value,Prod.mk.injEq,decide_eq_decide,sub_neg,sub_pos] at e
    simp only [Formula.Holds,le_antisymm_iff,← not_lt,e.1,e.2]
  | imp φ ψ ih jh =>
    obtain ⟨s,hs⟩ := ih hq.1
    obtain ⟨t,ht⟩ := jh hq.2
    refine ⟨s ∪ t,fun x y h => ?_⟩
    exact imp_congr (hs x y (fun p hp => h p (Finset.mem_union_left _ hp)))
      (ht x y (fun p hp => h p (Finset.mem_union_right _ hp)))

theorem qfRelation (D : Set (I → ℝ)) (g : (I → ℝ) → ℝ)
    (v : ℕ → MvPolynomial (Option I) ℝ) (P : Env → Prop) (hp : QFDefinable P)
    (h : ∀ x ∈ D, ∀ y, P (env v (CountGraph.point x y)) ↔ y = g x) :
    ∃ F : MvPolynomial (Option I) ℝ, F ≠ 0 ∧
      ∀ x ∈ D, eval (CountGraph.point x (g x)) F = 0 := by
  obtain ⟨φ,hq,hp⟩ := hp
  obtain ⟨s,hs⟩ := tests v φ hq
  let B := fun a : (↥s → Bool × Bool) => ∃ x : Option I → ℝ,
    φ.Holds (env v x) ∧ ∀ p : ↥s, polarity (eval x p.val) = a p
  apply CountGraph.relation D g (fun p : ↥s => p.val) B
  intro x hx y
  rw [← h x hx y,← hp]
  exact ⟨fun ⟨u,hu,he⟩ => (hs u _ (fun p hmem => he ⟨p,hmem⟩)).mp hu,
    fun hy => ⟨_,hy,fun _ => rfl⟩⟩

variable [Fintype I] [Fintype Q] [Fintype J] [Fintype Γ]

/-- Necessity through algebraicity on an open real domain, including the
case where the program reports the label before emptying its stack. -/
theorem pushdown (r : Step Q Γ J) (arm : Q → Γ → Option I)
    (q : Q ⊕ J) (w : List Γ) (j : J) (a : (I → ℕ) → J) (U : Set (I → ℝ))
    (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x)
    (lawful : ∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x)) :
    ∃ (D : Set (I → ℝ)) (F : MvPolynomial (Option I) ℝ), D.Nonempty ∧ IsOpen D ∧
      F ≠ 0 ∧ ∀ z ∈ D, Good z ∧ eval (CountGraph.point z (series a j z)) F = 0 := by
  obtain ⟨c,h,D,hd,ho,hs⟩ := seriesGraph r arm q w j a U hu hne hcube lawful
  let idx : Option I ⊕ Option I → ℕ := fun i => (Fintype.equivFin _ i).val
  have hi : Function.Injective idx := Fin.val_injective.comp (Fintype.equivFin _).injective
  let val : Option I ⊕ Option I → MvPolynomial (Option I) ℝ :=
    Sum.elim (fun i => C (i.elim h c)) (fun i => X i)
  let v := Function.extend idx val (fun _ => 0)
  let cv := fun e : Env => fun i : I => e (idx (.inl (some i)))
  let hv := fun e : Env => e (idx (.inl none))
  let zv := fun e : Env => fun i : I => e (idx (.inr (some i)))
  let yv := fun e : Env => e (idx (.inr none))
  have hp := CountEliminate.eliminate r arm q w j cv hv zv yv
    (fun _ => coord _) (coord _) (fun _ => coord _) (coord _)
  have he (x : Option I → ℝ) i : env v x (idx i) = eval x (val i) :=
    congrArg (eval x) (hi.extend_apply val (fun _ => 0) i)
  obtain ⟨F,hf,hrel⟩ := qfRelation D (series a j) v _ hp (by
    intro z hz y
    simpa only [cv,hv,zv,yv,he,val,Sum.elim_inl,Sum.elim_inr,Option.elim_some,
      Option.elim_none,eval_C,eval_X,CountGraph.point] using (hs z hz).2 y)
  exact ⟨D,F,hd,ho,hf,fun z hz => ⟨(hs z hz).1,hrel z hz⟩⟩

end CountAlgebraic
