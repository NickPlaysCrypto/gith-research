import Gluing

/-!
Uniform continuity of the old-graph decoder on all pairs of assignments.
No face, probe, seed or approximate-flatness hypotheses are used.
The length bound concerns words in the surviving alphabet after deletion.
-/
namespace Switch.Lipschitz
open Equiv Switch.Incidence Switch.Incidence.Color Switch.Assembly Switch.Gluing
open Switch.Contractible Switch.Amplify Switch.Presentation Switch.Repair
noncomputable section

variable {V S R α ι κ J T : Type} {P : Layout V S R} {K : Set (FreeGroup κ)}
    {j : Bool} {L n : ℕ} {D : Plan P K j ι J L n}

/-- A spelling of length at most two suffices, regardless of the lengths
    of any unreduced prefixes or the number of rows. -/
def ShortPot (D : Plan P K j ι J L n) : Prop :=
  ∀ i, ∃ xs : List ((Option (ι ⊕ κ) ⊕ J) × Bool),
    xs.length ≤ 2 ∧ D.pot i = Tagged.evalWord FreeGroup.of xs

def survives (j : Bool) : Letter T J → Bool
  | .t _ | .w | .extra _ => true
  | .z => j
  | _ => false

theorem readForm (D : Plan P K j ι J L n) (f : Field V α) (x : Letter (ι ⊕ κ) J) :
    correct j (read D f) x = if survives j x then observed P f (D.rep x) else 1 := by
  cases x with
  | z =>
    cases j
    · rfl
    · simp [correct, survives, Assembly.read, D.spare rfl]
  | _ => rfl

/-- The same branch and representative work simultaneously for both fields. -/
theorem YrowForm (B : Anchors D) (f : Field V α) (r : R) :
    Yrow D f r =
      if survives j (B.name r) then
        if B.pos r then observed P f (D.rep (B.name r))
        else (observed P f (D.rep (B.name r)))⁻¹
      else 1 := by
  unfold Yrow
  rw [B.code r]
  cases hp : B.pos r <;> cases hs : survives j (B.name r) <;>
    simp [readForm, hs]

variable [Fintype α] [Nonempty α] [DecidableEq α]
    {f g : Field V α} {e : ℝ}

theorem trClose {x y : Color} {v : V} (cl : Close P.toShape f g e)
    (pair : PairAt P.toShape x y v) :
    hamming (tr f x y v) (tr g x y v) ≤ 2*e := by
  unfold tr
  apply (productDistance _ _ _ _).trans
  rw [inverseDistance, two_mul]
  exact add_le_add (cl.1 _ _ pair.1) (cl.1 _ _ pair.2)

theorem observedClose (B : Anchors D) (cl : Close P.toShape f g e) (r : R) :
    hamming (observed P f r) (observed P g r) ≤ 4*e := by
  unfold observed dest base
  apply (productDistance _ _ _ _).trans
  rw [inverseDistance]
  linarith only [trClose cl (B.endMask r), trClose cl (B.startMask r)]

theorem YrowClose (B : Anchors D) (he : 0 ≤ e) (cl : Close P.toShape f g e) (r : R) :
    hamming (Yrow D f r) (Yrow D g r) ≤ 4*e := by
  rw [YrowForm B, YrowForm B]
  split
  · split
    · exact observedClose B cl _
    · rw [inverseDistance]
      exact observedClose B cl _
  · rw [hamming_self]
    positivity

theorem evalClose (x y : T → Perm α) (h : ∀ i, hamming (x i) (y i) ≤ e)
    (xs : List (T × Bool)) :
    hamming (Tagged.evalWord x xs) (Tagged.evalWord y xs) ≤ xs.length*e := by
  induction xs with
  | nil => simp [Tagged.evalWord, hamming_self]
  | cons t ts ih =>
    change hamming (Tagged.signed x t * Tagged.evalWord x ts)
      (Tagged.signed y t * Tagged.evalWord y ts) ≤ _
    apply (productDistance _ _ _ _).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    apply add_le_add ih _
    rcases t with ⟨t, _ | _⟩
    · exact (inverseDistance _ _).trans_le (h t)
    · exact h t

theorem potClose (B : Anchors D) (short : ShortPot D)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) (i : S) :
    hamming (FreeGroup.lift (read D f ∘ keep) (D.pot i))
      (FreeGroup.lift (read D g ∘ keep) (D.pot i)) ≤ 8*e := by
  obtain ⟨xs, cap, word⟩ := short i
  rw [word, Tagged.mapWord, Tagged.mapWord]
  have cost (t : Option (ι ⊕ κ) ⊕ J) :
      hamming ((FreeGroup.lift (read D f ∘ keep) ∘ FreeGroup.of) t)
        ((FreeGroup.lift (read D g ∘ keep) ∘ FreeGroup.of) t) ≤ 4*e := by
    simp only [Function.comp_apply, FreeGroup.lift_apply_of, Assembly.read]
    exact observedClose B cl _
  apply (evalClose _ _ cost xs).trans
  have cap' : (xs.length : ℝ) ≤ 2 := by exact_mod_cast cap
  nlinarith only [cap', he]

theorem ZslotClose (B : Anchors D) (short : ShortPot D)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) (i : S) :
    hamming (Zslot D f i) (Zslot D g i) ≤ 10*e := by
  have pair : PairAt P.toShape a b (P.src (D.root i)) :=
    ⟨P.src3 _ a, P.src3 _ b⟩
  unfold Zslot out
  apply (productDistance _ _ _ _).trans
  linarith only [trClose cl pair, potClose B short he cl i]

theorem bcClose (B : Anchors D) (he : 0 ≤ e) (cl : Close P.toShape f g e)
    (p : R × Bool) :
    hamming (BC P f (Yrow D f) p) (BC P g (Yrow D g) p) ≤ 6*e := by
  unfold BC base
  split
  · apply (productDistance _ _ _ _).trans
    linarith only [YrowClose B he cl p.1, trClose cl (B.startMask p.1)]
  · linarith only [trClose cl (B.startMask p.1), he]

theorem acClose (B : Anchors D) (short : ShortPot D)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) (i : S) :
    hamming (AC P f (Zslot D f) i) (AC P g (Zslot D g) i) ≤ 12*e := by
  unfold AC base
  apply (productDistance _ _ _ _).trans
  linarith only [ZslotClose B short he cl i, trClose cl (B.startMask (P.row i))]

theorem cClose (B : Anchors D) (he : 0 ≤ e) (cl : Close P.toShape f g e)
    {v : V} (hc : P.has c v) :
    hamming ((corrected D f).sp c v) ((corrected D g).sp c v) ≤ 7*e := by
  by_cases hb : P.has b v
  · simp only [corrected, repair, newSpoke, if_pos hb]
    apply (productDistance _ _ _ _).trans
    rw [inverseDistance]
    linarith only [bcClose B he cl (P.bc v), cl.1 b v hb]
  · simp only [corrected, repair, newSpoke, if_neg hb]
    exact (cl.1 c v hc).trans (by linarith)

theorem spokeClose (B : Anchors D) (short : ShortPot D)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) (x : Color) (v : V) (hx : P.has x v) :
    hamming ((corrected D f).sp x v) ((corrected D g).sp x v) ≤ 13*e := by
  cases x with
  | b => exact (cl.1 b v hx).trans (by linarith)
  | c => exact (cClose B he cl hx).trans (by linarith)
  | a =>
    by_cases hb : P.has b v
    · simp only [corrected, repair, newSpoke, if_pos hb]
      apply (productDistance _ _ _ _).trans
      linarith only [ZslotClose B short he cl (P.ab v), cl.1 b v hb, he]
    · simp only [corrected, repair, newSpoke, if_neg hb]
      apply (productDistance _ _ _ _).trans
      linarith only [acClose B short he cl (P.ac v), cl.1 c v (P.root v hb).2]

/-- If B is common, both endpoint spokes are retained. Otherwise C is
    common and at least one endpoint retains C, giving cost at most 1 + 7. -/
theorem ordinaryClose (B : Anchors D) (he : 0 ≤ e) (cl : Close P.toShape f g e)
    (v w : V) (adj : P.adj v w) :
    hamming ((corrected D f).lr v w) ((corrected D g).lr v w) ≤ 8*e := by
  by_cases hb : P.has b v ∧ P.has b w
  · simp only [corrected, repair, if_pos hb, newSpoke]
    apply (ratioDistance _ _ _ _).trans
    linarith only [cl.1 b v hb.1, cl.1 b w hb.2, he]
  have hc := P.common v w adj hb
  have retained (u : V) (h : P.has c u) (no : ¬ P.has b u) :
      hamming ((corrected D f).sp c u) ((corrected D g).sp c u) ≤ e := by
    simp only [corrected, repair, newSpoke, if_neg no]
    exact cl.1 _ _ h
  simp only [corrected, repair, if_neg hb]
  apply (ratioDistance _ _ _ _).trans
  change hamming ((corrected D f).sp c v) ((corrected D g).sp c v) +
    hamming ((corrected D f).sp c w) ((corrected D g).sp c w) ≤ _
  by_cases hv : P.has b v
  · have hw : ¬ P.has b w := fun h => hb ⟨hv,h⟩
    linarith only [cClose B he cl hc.1, retained w hc.2 hw]
  · linarith only [retained v hc.1 hv, cClose B he cl hc.2]

theorem correctedClose (B : Anchors D) (short : ShortPot D)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) :
    Close P.toShape (corrected D f) (corrected D g) (13*e) := by
  exact ⟨spokeClose B short he cl, fun v w h =>
    (ordinaryClose B he cl v w h).trans (by linarith)⟩

end
end Switch.Lipschitz
