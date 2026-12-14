import Project
import Lift

/-! Eliminate both return kernels and raw biases from the label graph. -/
noncomputable section
namespace CountEliminate
open CountStack CountOutput CountProject CountLift CountLaw CountFactory
open Submission.Helpers
open scoped Classical
variable {I Q J Γ S : Type} [Fintype S] [Fintype Γ]
variable [Fintype I] [Fintype Q] [Fintype J]

def regular (K : Env → Kernel S Γ ℝ) := ∀ q a b, Reg (fun e => K e q a b)

theorem kernelAll (P : Env → Kernel S Γ ℝ → Prop)
    (h : ∀ k (K : Env → Kernel S Γ ℝ), regular K →
      QFDefinable (fun e => P (drop k e) (K e))) :
    QFDefinable (fun e => ∀ K, P e K) := by
  apply (allVec (fun e (v : S × Γ × S → ℝ) => P e (fun q a b => v (q,a,b)))
    (fun k v hv => h k (fun e q a b => v e (q,a,b)) (fun q a b => hv (q,a,b)))).congr
  intro e
  exact ⟨fun H K => H (fun t => K t.1 t.2.1 t.2.2),fun H _ => H _⟩

theorem kernelEx (P : Env → Kernel S Γ ℝ → Prop)
    (h : ∀ k (K : Env → Kernel S Γ ℝ), regular K →
      QFDefinable (fun e => P (drop k e) (K e))) :
    QFDefinable (fun e => ∃ K, P e K) := by
  apply (kernelAll (fun e K => ¬ P e K) (fun k K hK => (h k K hK).not)).not.congr
  intro e
  simp

theorem kernelLe (K H : Env → Kernel S Γ ℝ) (hk : regular K) (hh : regular H) :
    QFDefinable (fun e => K e ≤ H e) := by
  exact QFDefinable.forall_finite _ (fun q => QFDefinable.forall_finite _ (fun a =>
    QFDefinable.forall_finite _ (fun b => leq (hk q a b) (hh q a b))))

omit [Fintype Γ] in
theorem regWord (K : Env → Kernel S Γ ℝ) (hk : regular K) (w : List Γ) (q b : S) :
    Reg (fun e => word (K e) w q b) := by
  induction w generalizing q with
  | nil =>
    rw [show (fun e => word (K e) [] q b) = (fun _ => if q=b then 1 else 0) by rfl]
    by_cases h : q=b
    · simpa only [if_pos h] using one
    · simpa only [if_neg h] using zero
  | cons a w ih =>
    simp only [word]
    apply total
    exact fun c => times (hk q a c) (ih c)

omit [Fintype I] in
theorem regCoin (x : Env → I → ℝ) (hx : ∀ i, Reg (fun e => x e i)) (a : Option I) (b : Bool) :
    Reg (fun e => coin (x e) a b) := by
  have ha : Reg (fun e => a.elim 0 (x e)) := by
    cases a
    · exact zero
    · exact hx _
  cases b
  · exact minus one ha
  · exact ha

variable (r : Step Q Γ J) (arm : Q → Γ → Option I)
omit [Fintype I] in
theorem sol (x : Env → I → ℝ) (hx : ∀ i, Reg (fun e => x e i))
    (K : Env → Kernel (Q ⊕ J) Γ ℝ) (hk : regular K) :
    QFDefinable (fun e => solution r arm (x e) (K e)) := by
  simp only [solution,transitionEval]
  apply QFDefinable.and
  · exact kernelLe (fun _ => 0) K (fun _ _ _ => zero) hk
  apply QFDefinable.forall_finite
  intro q
  apply QFDefinable.forall_finite
  intro a
  apply QFDefinable.forall_finite
  intro b
  apply eqn _ (hk q a b)
  unfold system
  apply total
  exact fun i => times (regCoin x hx (select arm q a) i) (regWord K hk _ _ _)

variable (q : Q ⊕ J) (w : List Γ) (j : J)
omit [Fintype I] in
theorem eliminateReturns (x : Env → I → ℝ) (hx : ∀ i, Reg (fun e => x e i))
    (y : Env → ℝ) (hy : Reg y) :
    QFDefinable (fun e => graph r arm (x e) q w j (y e)) := by
  simp only [graph,startEval]
  apply kernelEx
  intro k K hk
  apply QFDefinable.and (sol r arm _ (fun i => lower (hx i) k) K hk)
  apply QFDefinable.and _ (eqn (regWord K hk w q (.inr j)) (lower hy k))
  apply kernelAll
  intro l H hh
  exact (sol r arm _ (fun i => lower (lower (hx i) k) l) H hh).imp
    (kernelLe (fun e => K (drop l e)) H (fun i a b => lower (hk i a b) l) hh)

theorem eliminate (c : Env → I → ℝ) (h : Env → ℝ) (z : Env → I → ℝ) (y : Env → ℝ)
    (hc : ∀ i, Reg (fun e => c e i)) (hh : Reg h) (hz : ∀ i, Reg (fun e => z e i))
    (hy : Reg y) : QFDefinable (fun e => lifted r arm q w j (c e) (h e) (z e) (y e)) := by
  unfold lifted
  apply someVec
  intro k x hx
  apply QFDefinable.and
  · simp only [box,Set.mem_ofPred_eq,abs_le]
    apply QFDefinable.forall_finite
    intro i
    have hd := minus (hx i) (lower (hc i) k)
    have hn := minus zero (lower hh k)
    simp only [zero_sub] at hn
    exact (leq hn hd).and (leq hd (lower hh k))
  apply QFDefinable.and
  · simp only [funext_iff]
    exact QFDefinable.forall_finite _ fun i =>
      eqn (times (hx i) (minus one (hx i))) (lower (hz i) k)
  apply eliminateReturns r arm q w j x hx
  apply times _ (lower hy k)
  unfold stop
  apply product
  exact fun i => minus one (lower (hz i) k)

end CountEliminate
