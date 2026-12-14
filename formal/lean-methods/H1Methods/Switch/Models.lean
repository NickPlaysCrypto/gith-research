import H1Methods.Switch.Compiler

/-! Equality of the concrete solution sets on the same named generators.
Independent of the word, not just equality of cardinalities. -/
namespace Switch.Models
open Switch.Presentation Letter Switch.Repair
variable {ι κ J T : Type} [Group T]
variable {j : Bool} {f : Letter (ι ⊕ κ) J → T}
variable {R : Set (FreeGroup (Option ι))} {S : Set (FreeGroup κ)}

theorem idempotent (j : Bool) (f : Letter (ι ⊕ κ) J → T) :
    correct j (correct j f) = correct j f := by
  funext v
  cases v <;> cases j <;> rfl

theorem valid_iff_fixed [Finite T] :
    Valid (Seed.mix R S) j f ↔ correct j f = f := by
  constructor
  · intro v
    have e := proj_factor_finite (eval v)
    funext k
    have eq := DFunLike.congr_fun e (PresentedGroup.of k)
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,eval_of] at eq
    rw [← eq]
    -- Evaluate the right hand side on the free retract.
    cases k <;> cases j <;> simp [proj,forget,inc,keep,correct]
  · intro h
    have e : Valid (Seed.mix R S) j (correct j f) := exact_correction j f
    rwa [h] at e

theorem same_models [Finite T] (R R' : Set (FreeGroup (Option ι)))
    (S S' : Set (FreeGroup κ)) (j : Bool) :
    {f : Letter (ι ⊕ κ) J → T | Valid (Seed.mix R S) j f} =
    {f : Letter (ι ⊕ κ) J → T | Valid (Seed.mix R' S') j f} := by
  ext f
  exact valid_iff_fixed.trans valid_iff_fixed.symm

/-- Correction uses only one fixed subsystem, and repairs all other input
relators at once. The output is common even for an infinite set of words. -/
theorem simultaneous {δ ε : ℝ} (obs : Obstruction S δ) (hd : 0 < δ) (hd' : δ < 1)
    {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {p : Letter (ι ⊕ κ) J → Equiv.Perm A} (he : 0 ≤ ε)
    (hn : Near (∅ : Set (FreeGroup (Option ι))) S j p ε) :
    (∀ R' : Set (FreeGroup (Option ι)), Valid (Seed.mix R' S) j (correct j p)) ∧
    ∀ l, Amplify.hamming (p l) (correct j p l) ≤ rate δ * ε :=
  ⟨fun _ => exact_correction _ _, (linear_repair obs hd hd' he hn).2⟩

end Switch.Models
