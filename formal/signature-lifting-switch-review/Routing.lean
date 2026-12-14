import Lipschitz
import Compiler
import Preparation

/-!
A constructor for the old-graph repair from a permutation of slots, signed
row names, literal fixed cycles, and local stack transitions. No equality of
free-group potentials, estimates on permutations or flatness is an input.
-/
namespace Switch.Routing
open Equiv Switch.Assembly Switch.Gluing Switch.Lipschitz Switch.Presentation
open Switch.Incidence Switch.Compiler
noncomputable section

variable {T J R ι κ α : Type} {j : Bool} {L n : ℕ}

/-- The spare and joined z share a surviving coordinate. -/
def project (j : Bool) : Letter T J → Option (Option T ⊕ J)
  | .w => some (.inl none)
  | .z => if j then some (.inl none) else none
  | .t x => some (.inl (some x))
  | .extra y => some (.inr y)
  | _ => none

def projectSigned (j : Bool) (x : Letter T J × Bool) : Option ((Option T ⊕ J) × Bool) :=
  (project j x.1).map (fun i => (i,x.2))

def optional : Option (T × Bool) → FreeGroup T
  | none => 1
  | some x => Tagged.signed FreeGroup.of x

theorem projectedLetter (j : Bool) (x : Letter T J × Bool) :
    FreeGroup.lift (forget j) (Tagged.signed FreeGroup.of x) =
      optional (projectSigned j x) := by
  rcases x with ⟨x, _ | _⟩ <;> cases x <;> cases j <;>
    simp [Tagged.signed, forget, optional, projectSigned, project]

/-- Lists are in traversal order, so the top of the stack is at the right.
    A push is sound even without requiring that the result be reduced. -/
inductive Update : List (T × Bool) → Option (T × Bool) → List (T × Bool) → Prop
  | stay (xs) : Update xs none xs
  | push (xs) (x) : Update xs (some x) (xs ++ [x])
  | pop (xs) (x : T) (b : Bool) : Update (xs ++ [(x,!b)]) (some (x,b)) xs

theorem updateWord {xs ys : List (T × Bool)} {x : Option (T × Bool)}
    (step : Update xs x ys) :
    Tagged.evalWord FreeGroup.of ys = Tagged.evalWord FreeGroup.of xs * optional x := by
  cases step with
  | stay => simp [optional]
  | push => rw [Tagged.evalAppend]; simp [Tagged.evalWord, optional]
  | pop xs x b =>
    rw [Tagged.evalAppend, mul_assoc]
    cases b <;> simp [Tagged.evalWord, optional, Tagged.signed]

theorem stayEq {xs ys : List (T × Bool)} (h : Update xs none ys) : ys = xs := by
  cases h
  rfl

def rowWord (labels : R → T × Bool) (r : R) : FreeGroup T :=
  Tagged.signed FreeGroup.of (labels r)

theorem stackAdvance (j : Bool) (x : Letter T J × Bool)
    {xs ys : List ((Option T ⊕ J) × Bool)} (h : Update xs (projectSigned j x) ys) :
    Tagged.evalWord FreeGroup.of ys = Tagged.evalWord FreeGroup.of xs *
      FreeGroup.lift (forget j) (Tagged.signed FreeGroup.of x) := by
  rw [projectedLetter]
  exact updateWord h

variable {σ : Perm (Slot R)} {K : Set (FreeGroup κ)}

/-- A local description of the compiler output. The row word has one sign
    and one name. Only names actually used in rows need positive representatives.
    The raw trace starts at the last Y source of its cycle. -/
structure Schedule (σ : Perm (Slot R)) (K : Set (FreeGroup κ)) (j : Bool)
    (ι J : Type) (L n : ℕ) where
  labels : R → Letter (ι ⊕ κ) J × Bool
  rep : Letter (ι ⊕ κ) J → R
  positive : ∀ r, labels (rep (labels r).1) = ((labels r).1,true)
  spare : j = true → rep Letter.w = rep Letter.z
  bound : 2 ≤ L
  fixed : Preparation.FixedRows (layout σ) (rowWord labels) K j L
  root : Slot R → Slot R
  stationary : ∀ i, root (σ i) = root i
  rooted : ∀ i, root (root i) = root i
  stack : Slot R → List ((Option (ι ⊕ κ) ⊕ J) × Bool)
  cap : ∀ i, (stack i).length ≤ 2
  empty : ∀ i, stack (root i) = []
  update : ∀ i, Update (stack (σ.symm i)) (projectSigned j (labels i.1)) (stack i)
  start : Slot R
  startRoot : root start = start
  erase : ∀ t, t < 10*n+9 → project j (labels (σ^[t+1] start).1).1 = none
  reset : Slot R → Prop
  restart : ∀ i, reset i → stack i = []
  positions : ∀ i, (∃ k, k ≤ L ∧ σ^[k] (root i) = i) ∨
    (∃ t, t ≤ 10*n+9 ∧ i = σ^[t] start) ∨
    (∃ u k, reset u ∧ k ≤ 9 ∧ σ^[k] u = i)

variable (H : Schedule σ K j ι J L n)

theorem preceding (σ : Perm (Slot R)) (v : Slot R) (t : ℕ) :
    σ.symm (σ^[t+1] v) = σ^[t] v := by
  rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]

theorem trail {u v : Slot R} {k : ℕ} (walk : σ^[k] u = v) :
    Trail (layout σ).prev u v k :=
  ⟨fun t => σ^[t] u, rfl, walk, fun t _ => preceding σ u t⟩

theorem stable (i : Slot R) : H.root (σ.symm i) = H.root i := by
  simpa using (H.stationary (σ.symm i)).symm

/-- The raw input consists of erased letters. Its empty stack and root
    follow from the local checks, including at t = 0. -/
theorem rawEmpty (t : ℕ) (ht : t ≤ 10*n+9) :
    H.root (σ^[t] H.start) = H.start ∧ H.stack (σ^[t] H.start) = [] := by
  induction t with
  | zero =>
    have h := H.empty H.start
    rw [H.startRoot] at h
    exact ⟨H.startRoot, h⟩
  | succ t ih =>
    have prev := ih (by omega)
    have s := H.update (σ^[t+1] H.start)
    rw [preceding, projectSigned, H.erase t ht] at s
    exact ⟨by rw [Function.iterate_succ_apply', H.stationary, prev.1],
      (stayEq s).trans prev.2⟩

/-- Constructor for the quantitative theorem. -/
def plan : Plan (layout σ) K j ι J L n where
  word := rowWord H.labels
  signed := by
    intro r
    refine ⟨(H.labels r).1, ?_⟩
    unfold rowWord Tagged.signed
    split <;> simp
  rep := H.rep
  spare := H.spare
  derive := Preparation.deriveFromRows H.fixed H.bound
  root := H.root
  pot i := Tagged.evalWord FreeGroup.of (H.stack i)
  steady := stable H
  origin i := ⟨by rw [H.empty]; rfl, H.rooted i⟩
  advance i := stackAdvance j (H.labels i.1) (H.update i)
  raw t := σ^[t] H.start
  trace t _ := preceding σ _ t
  killed t ht := ⟨(rawEmpty H t ht).1, by rw [(rawEmpty H t ht).2]; rfl⟩
  reset := H.reset
  restart i hi := by rw [H.restart i hi]; rfl
  cover := by
    intro i
    rcases H.positions i with ⟨k,hk,p⟩ | q | ⟨u,k,r,hk,p⟩
    · exact Or.inl ⟨k,hk,trail p⟩
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr ⟨u,k,r,hk,trail p⟩)

def anchors : Anchors (plan H) where
  atSource := Compiler.atSource σ
  startMask := Compiler.startMask σ
  endMask := Compiler.endMask σ
  atStart := Compiler.atStart σ
  atEnd := Compiler.atEnd σ
  name r := (H.labels r).1
  pos r := (H.labels r).2
  code _ := rfl
  first r := by
    change Tagged.signed FreeGroup.of (H.labels (H.rep (H.labels r).1)) = _
    rw [H.positive]
    rfl
  sign r eq := by
    change r = H.rep (H.labels r).1 at eq
    have h := H.positive r
    rw [← eq] at h
    exact congrArg Prod.snd h

theorem shortPot : ShortPot (plan H) :=
  fun i => ⟨H.stack i, H.cap i, rfl⟩

theorem decoderFlat (f : Field (Vertex R) α) :
    Flat (shape σ) (corrected (plan H) f) := exactResult (plan H) f

theorem decoderClose [Fintype α] [Nonempty α] [DecidableEq α]
    {f g : Field (Vertex R) α} {e : ℝ} (he : 0 ≤ e) (cl : Close (shape σ) f g e) :
    Close (shape σ) (corrected (plan H) f) (corrected (plan H) g) (13*e) :=
  correctedClose (anchors H) (shortPot H) he cl

end
end Switch.Routing
