import RealQE

/-! Use Forall's real quantifier elimination proof on finite vectors.
Parameters stay free in the ambient environment, including any box endpoints. -/
noncomputable section
namespace CountProject
open LeanEval.ProgramVerification.RealClosedFieldQE
open Submission.Helpers
open Submission.LeanEval.ProgramVerification.RealClosedFieldQE (qe holds_qe isQF_qe)
open scoped Classical

def Reg (f : Env → ℝ) : Prop := ∃ t : Term, ∀ e, t.eval e = f e
def drop (k : ℕ) (e : Env) : Env := fun i => e (i+k)

theorem shift (t : Term) (k : ℕ) : Reg (fun e => t.eval (drop k e)) := by
  induction t with
  | var i => exact ⟨.var (i+k),fun _ => rfl⟩
  | const i => exact ⟨.const i,fun _ => rfl⟩
  | add u v hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨.add a b, fun e => by simp [Term.eval,ha,hb]⟩
  | mul u v hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨.mul a b, fun e => by simp [Term.eval,ha,hb]⟩
  | neg u hu =>
    obtain ⟨a,ha⟩ := hu
    exact ⟨.neg a, fun e => by simp [Term.eval,ha]⟩

theorem lower {f : Env → ℝ} (h : Reg f) (k : ℕ) : Reg (fun e => f (drop k e)) := by
  obtain ⟨t,ht⟩ := h
  simp_rw [← ht]
  exact shift t k

theorem coord (i : ℕ) : Reg (fun e => e i) := ⟨.var i,fun _ => rfl⟩
theorem zero : Reg (fun _ => 0) := ⟨.const 0, fun e => by simp [Term.eval]⟩
theorem one : Reg (fun _ => 1) := ⟨.const 1, fun e => by simp [Term.eval]⟩
variable {f g : Env → ℝ}
theorem plus (hf : Reg f) (hg : Reg g) : Reg (fun e => f e + g e) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨u,hu⟩ := hg
  exact ⟨.add t u,fun e => by simp [Term.eval,ht,hu]⟩
theorem times (hf : Reg f) (hg : Reg g) : Reg (fun e => f e * g e) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨u,hu⟩ := hg
  exact ⟨.mul t u,fun e => by simp [Term.eval,ht,hu]⟩
theorem minus (hf : Reg f) (hg : Reg g) : Reg (fun e => f e - g e) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨u,hu⟩ := hg
  exact ⟨.add t (.neg u),fun e => by simp [Term.eval,ht,hu,sub_eq_add_neg]⟩
theorem eqn (hf : Reg f) (hg : Reg g) : QFDefinable (fun e => f e = g e) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨u,hu⟩ := hg
  exact ⟨.eq t u,trivial,fun e => by simp [Formula.Holds,ht,hu]⟩
theorem leq (hf : Reg f) (hg : Reg g) : QFDefinable (fun e => f e ≤ g e) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨u,hu⟩ := hg
  exact ⟨.not (.lt u t),⟨trivial,trivial⟩,fun e => by simp [Formula.not,Formula.Holds,ht,hu]⟩

variable {I : Type} [Fintype I]
theorem total (f : Env → I → ℝ) (hf : ∀ i, Reg (fun e => f e i)) :
    Reg (fun e => ∑ i, f e i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus (hf i) ih

theorem product (f : Env → I → ℝ) (hf : ∀ i, Reg (fun e => f e i)) :
    Reg (fun e => ∏ i, f e i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact times (hf i) ih

theorem allScalar (P : Env → ℝ → Prop)
    (h : QFDefinable (fun e => P (drop 1 e) (e 0))) :
    QFDefinable (fun e => ∀ x, P e x) := by
  obtain ⟨φ,_,hp⟩ := h
  refine ⟨qe (.all φ),isQF_qe _,fun e => (holds_qe _ _).trans ?_⟩
  rw [Formula.Holds]
  exact forall_congr' fun x => hp (cons x e)

theorem allVec (P : Env → (I → ℝ) → Prop)
    (h : ∀ k (v : Env → I → ℝ), (∀ i, Reg (fun e => v e i)) →
      QFDefinable (fun e => P (drop k e) (v e))) : QFDefinable (fun e => ∀ v, P e v) := by
  revert P
  refine Fintype.induction_empty_option
    (P := fun A _ => ∀ P : Env → (A → ℝ) → Prop,
      (∀ k (v : Env → A → ℝ), (∀ i, Reg (fun e => v e i)) →
        QFDefinable (fun e => P (drop k e) (v e))) → QFDefinable (fun e => ∀ v, P e v))
    ?_ ?_ ?_ I
  · intro A B _ eq ih P h
    apply (ih (fun e v => P e (v ∘ eq.symm)) (fun k v hv =>
      h k (fun e => v e ∘ eq.symm) fun i => hv (eq.symm i))).congr
    exact fun e => ⟨fun H v => by simpa [Function.comp_def] using H (v ∘ eq),
      fun H v => H _⟩
  · intro P h
    apply (h 0 (fun _ => PEmpty.elim) (fun i => i.elim)).congr
    intro e
    exact ⟨fun H v => by rwa [Subsingleton.elim v (PEmpty.elim : PEmpty → ℝ)],
      fun H => H _⟩
  · intro A _ ih P h
    suffices QFDefinable (fun e => ∀ x, ∀ v : A → ℝ, P e (fun i => i.elim x v)) by
      apply this.congr
      intro e
      constructor
      · intro H v
        have eq : (fun i : Option A => i.elim (v none) (v ∘ some)) = v := by
          funext i; cases i <;> rfl
        simpa only [eq] using H (v none) (v ∘ some)
      · exact fun H _ _ => H _
    apply allScalar
    apply ih
    intro k v hv
    have d (e) : drop 1 (drop k e) = drop (k+1) e := by
      funext i
      simp only [drop, Nat.add_assoc, Nat.add_comm 1 k]
    simp_rw [d]
    apply h (k+1) (fun e i => i.elim (drop k e 0) (v e))
    rintro (_|i)
    · exact coord (0+k)
    · exact hv i

theorem someVec (P : Env → (I → ℝ) → Prop)
    (h : ∀ k (v : Env → I → ℝ), (∀ i, Reg (fun e => v e i)) →
      QFDefinable (fun e => P (drop k e) (v e))) : QFDefinable (fun e => ∃ v, P e v) := by
  apply (allVec (fun e v => ¬ P e v) (fun k v hv => (h k v hv).not)).not.congr
  intro e
  simp

end CountProject
