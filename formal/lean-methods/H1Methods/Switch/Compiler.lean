import H1Methods.Switch.OneRelation

/-! An actual compiler for the one new relator in the fixed presentation.
The target alphabet is the indicated subset of its named generators. -/
namespace Switch.Compiler
open Switch.OneRelation Switch.Seed Switch.Fragment Switch.StableGap Switch.Repair
open Switch.Reduction PresentedGroup
variable {X : Type}

def piece (p : X × Bool) : Word (Alphabet X) :=
  cond p.2 [(some none,true),(some (some p.1),false)]
    [(some (some p.1),true),(some none,false)]

def compile (w : Word X) : Word (Alphabet X) :=
  (none,true) :: (w.reverse.flatMap piece)

theorem size (w : Word X) : (compile w).length = 2*w.length+1 := by
  have h (v : Word X) : (v.flatMap piece).length = 2*v.length := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      have e : (piece p).length = 2 := by cases p with | mk x b => cases b <;> rfl
      rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons]; omega
  simp [compile,h]

theorem inverse_code (w : Word X) :
    FreeGroup.mk (w.reverse.flatMap piece) = (sub (FreeGroup.mk w))⁻¹ := by
  induction w with
  | nil => change 1 = (sub 1 : FreeGroup (Alphabet X))⁻¹; rw [map_one,inv_one]
  | cons p w ih =>
    rw [List.reverse_cons,List.flatMap_append,← FreeGroup.mul_mk,ih]
    have h : FreeGroup.mk (p::w) = FreeGroup.mk [p] * FreeGroup.mk w := rfl
    rw [h,map_mul,mul_inv_rev]
    congr 1
    rcases p with ⟨x,_|_⟩
    · change diff x = (sub (FreeGroup.of x)⁻¹)⁻¹
      simp [sub]
    · change FreeGroup.of (some none) * (FreeGroup.of (some (some x)))⁻¹ =
        (sub (FreeGroup.of x))⁻¹
      simp [sub,diff]

theorem correct (w : Word X) : FreeGroup.mk (compile w) = test (FreeGroup.mk w) := by
  change FreeGroup.of none * FreeGroup.mk (w.reverse.flatMap piece) = _
  rw [inverse_code]; rfl

variable [Primcodable X]
theorem piece_primitive : Primrec (@piece X) := by
  have p : Primrec (fun q : X × Bool => some (some q.1)) :=
    Primrec.option_some.comp (Primrec.option_some.comp Primrec.fst)
  exact Primrec.cond Primrec.snd
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
      (p.pair (Primrec.const false)) (Primrec.const [])))
    (Primrec.list_cons.comp (p.pair (Primrec.const true)) (Primrec.const _))

theorem primitive : Primrec (@compile X) :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.list_flatMap Primrec.list_reverse
    (piece_primitive.comp₂ Primrec₂.right))

variable {G : Type} [Group G] [DecidableEq G] {F : Finset G} {δ : ℝ}
variable (U : Set (FreeGroup X))

abbrev target (F : Finset G) (q : Word (Alphabet X)) :=
  Output (insert (FreeGroup.mk q) (base U)) (laws F) true Empty

/-- The algorithm gets the extra word itself. Every word over these letters
is allowed, including words outside the compiler image. -/
theorem no_recognizer (tf : TF U)
    (hard : ¬ ComputablePred (fun v : Word X => mk U (FreeGroup.mk v) = 1))
    (hs : Good (laws F)) (hd : 0 < δ) (obs : Obstruction (laws F) δ) :
    ¬ Solves (fun _ : Word (Alphabet X) => True)
      (fun q (b : ℕ) => b = 0 ↔ Sofic (target U F q)) := by
  intro alg
  apply hard
  have ht : ComputablePred (fun b : ℕ => b = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  refine computable_of_promised (primitive (X:=X)).to_comp (fun _ => trivial) ht ?_ alg
  intro v b hb
  apply Iff.trans hb
  unfold target
  rw [correct]
  exact sofic_iff U _ Empty tf hs hd obs

end Switch.Compiler
