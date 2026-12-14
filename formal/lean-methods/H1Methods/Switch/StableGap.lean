import H1Methods.Switch.Reflect
import H1Methods.Switch.FreeSofic

/-! The uniform permutation repair and undecidability conclusions for the
same fixed finite seed. The existence of the ambient example and the source
family are parameters, not conclusions of these theorems. -/
noncomputable section
namespace Switch.StableGap
open Switch.Presentation Switch.Seed Switch.Fragment Switch.Repair Switch.Reduction
open Switch.Hardness Equiv Switch.Amplify

variable {G : Type} [Group G] [DecidableEq G] {F : Finset G}
variable {δ : ℝ} {ι : Type} {R : Set (FreeGroup (Option ι))}

theorem free_case {j : Bool} {κ J : Type} {U : Set (FreeGroup (Option κ))}
    (h : (PresentedGroup.of (Letter.x none) : System U j J) = 1) :
    Sofic (System U j J) :=
  subgroup (freeIso h).toMonoidHom (freeIso h).injective (FreeSofic.free_sofic _)

theorem split_sofic (R : Set (FreeGroup (Option ι))) (J : Type) :
    Sofic (System R false J) := free_case split_kills

theorem joined_sofic_iff (J : Type) (hs : Good (laws F)) (hd : 0 < δ)
    (obs : Obstruction (laws F) δ) (pr : Promise R) :
    Sofic (Output R (laws F) true J) ↔ Subsingleton (PresentedGroup R) :=
  ⟨fun h => pr.resolve_right (fun g => output_nonsofic F J hd obs g hs h),
    fun ht => free_case (mix_kills J ht)⟩

def Uniform (F : Finset G) (C : ℝ) : Prop :=
  ∀ (ι J : Type) (R : Set (FreeGroup (Option ι))) (j : Bool)
    (A : Type) [Fintype A] [Nonempty A] [DecidableEq A]
    (f : Letter (ι ⊕ Mark F) J → Perm A) (ε : ℝ), 0 ≤ ε →
    Near R (laws F) j f ε →
      Valid (mix R (laws F)) j (correct j f) ∧ ∀ l, hamming (f l) (correct j f l) ≤ C * ε

theorem uniform (hd : 0 < δ) (hd' : δ < 1) (obs : Obstruction (laws F) δ) :
    Uniform F (rate δ) := by
  intro ι J R j A fA nA dA f ε he hn
  exact linear_repair obs hd hd' he hn

variable {n : ℕ}
abbrev out (F : Finset G) (j : Bool) (t : Lists n) :=
  Output (readLists t) (laws F) j Empty
def promised (t : Lists n) := Promise (readLists t)
def soficBit (F : Finset G) (t : Lists n) (b : ℕ) :=
  b = 0 ↔ Sofic (out F true t)

theorem stable_hardness {α : Type} [Primcodable α]
    (tf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) (ns : ¬Sofic G)
    (w : α → Lists n) (cw : Computable w) (hp : ∀ i, promised (w i))
    (hard : ¬ ComputablePred (fun i => Subsingleton (PresentedGroup (readLists (w i))))) :
    ∃ (F : Finset G) (C : ℝ), Finite (Mark F) ∧ (laws F).Finite ∧ Uniform F C ∧
      (∀ t : Lists n, promised t →
        (Sofic (out F true t) ↔ Subsingleton (PresentedGroup (readLists t)))) ∧
      (¬ Solves (@promised n) (soficBit F)) ∧
      (¬ Solves (@promised n) (fun t z =>
        |decode z - Gap.distance (out F true t) (out F false t)| < 1/2)) ∧
      (∀ ε : ℝ, Solves (@promised n) (fun t z =>
        |decode z - Gap.distance (out F true t) (out F false t)| ≤ ε) ↔ 1/2 ≤ ε) := by
  obtain ⟨F,δ,fin,hs,hd,hd',obs⟩ := extract tf ns
  have iffS (t : Lists n) (h : promised t) :
      Sofic (out F true t) ↔ Subsingleton (PresentedGroup (readLists t)) :=
    joined_sofic_iff Empty hs hd obs h
  have r : Realizes (fun i => Subsingleton (PresentedGroup (readLists (w i))))
      promised (out F true) (out F false) :=
    ⟨w,cw,hp,fun i => mixed_iso_iff Empty (hp i) hs⟩
  refine ⟨F,rate δ,marks_finite F,fin,uniform hd hd' obs,iffS,?_,
    no_approx r hard,closed_error_iff r hard⟩
  intro alg
  apply hard
  have ht : ComputablePred (fun b : ℕ => b = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  exact computable_of_promised cw hp ht (fun i b hb =>
    Iff.trans hb (iffS _ (hp i))) alg

end Switch.StableGap
