import H1Methods.Switch.Separation
import H1Methods.Switch.Reduction

/-! Two input models. The explicit list result uses a hardness hypothesis.
The finite-support predicate result uses only mathlib's halting theorem.
The distinction is essential because a support bound need not be computable. -/
noncomputable section
namespace Switch.Hardness
open Switch.Presentation Switch.Reduction
open Nat.Partrec (Code)
open PresentedGroup

abbrev Lists (n : ℕ) := List (List (Option (Fin n) × Bool))

def readLists {n} (w : Lists n) : Set (FreeGroup (Option (Fin n))) :=
  {r | r ∈ w.map FreeGroup.mk}

theorem finite_read {n} (w : Lists n) : (readLists w).Finite :=
  List.finite_toSet _

variable {n : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

/-- The input index, the two diagram carriers and the promise can use
different encodings. No computation in the comparison isomorphisms is needed. -/
def transport (R : α → Set (FreeGroup (Option (Fin n)))) (J : α → Type)
    (h : ∀ i, Promise (R i)) {Q : β → Prop}
    {G H : β → Type} [∀ b, Group (G b)] [∀ b, Group (H b)]
    {f : α → β} (cf : Computable f) (pr : ∀ i, Q (f i))
    (l : ∀ i, G (f i) ≃* System (R i) true (J i))
    (r : ∀ i, H (f i) ≃* System (R i) false (J i)) :
    Realizes (fun i => Subsingleton (PresentedGroup (R i))) Q G H where
  code := f
  computable := cf
  promised := pr
  recognizes i := by
    rw [← iso_iff (J i) (h i)]
    exact ⟨fun ⟨e⟩ => ⟨((l i).symm.trans e).trans (r i)⟩,
           fun ⟨e⟩ => ⟨((l i).trans e).trans (r i).symm⟩⟩

abbrev explicitGroup (j : Bool) (w : Lists n) := System (readLists w) j Empty

/-- A computable hard family of *explicit* finite lists is sufficient. -/
theorem explicit_threshold (w : α → Lists n) (cw : Computable w)
    (hp : ∀ i, Promise (readLists (w i)))
    (hard : ¬ ComputablePred (fun i => Subsingleton (PresentedGroup (readLists (w i)))))
    (ε : ℝ) :
    Solves (fun t : Lists n => Promise (readLists t)) (fun t z =>
      |decode z - Gap.distance (explicitGroup true t) (explicitGroup false t)| ≤ ε)
      ↔ 1 / 2 ≤ ε :=
  closed_error_iff (G:=explicitGroup true) (H:=explicitGroup false)
    ⟨w, cw, hp, fun i => iso_iff Empty (hp i)⟩ hard ε

def stage (c : Code) (k : ℕ) := (Code.evaln k c 0).isSome = true

def active (c : Code) (k : ℕ) := stage c k ∧ (k < 2 ∨ ¬stage c (k-2))

theorem stage_primitive : PrimrecPred (fun p : Code × ℕ => stage p.1 p.2) :=
  Primrec.eq.comp (Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))))
    (Primrec.const true)

theorem active_primitive : PrimrecPred (fun p : Code × ℕ => active p.1 p.2) :=
  stage_primitive.and ((Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).or
    (stage_primitive.comp (Primrec.fst.pair
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)))).not)

theorem stage_mono {c : Code} {k j : ℕ} (h : k ≤ j) (e : stage c k) : stage c j := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp e
  exact Option.isSome_iff_exists.mpr ⟨v, Code.evaln_mono h hv⟩

theorem halts_iff (c : Code) : (c.eval 0).Dom ↔ ∃ k, stage c k := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hv
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨v,hk⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨v,Code.evaln_sound hv⟩

theorem support (c : Code) (h : (c.eval 0).Dom) :
    ∃ k, ∀ j, active c j ↔ j = k ∨ j = k+1 := by
  classical
  have ex := (halts_iff c).mp h
  let k := Nat.find ex
  have st : stage c k := Nat.find_spec ex
  have below (j) (hj : stage c j) : k ≤ j := Nat.find_min' ex hj
  refine ⟨k,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨hj,hj'⟩
    have b := below _ hj
    by_cases big : k+2 ≤ j
    · exact False.elim ((hj'.resolve_left (by omega)) (stage_mono (by omega : k ≤ j-2) st))
    · omega
  · intro e
    refine ⟨stage_mono (by omega : k ≤ j) st, or_iff_not_imp_left.mpr ?_⟩
    intro hn hj
    have := below _ hj
    omega

abbrev F := FreeGroup (Option Empty)
def power (k : ℕ) : F := (FreeGroup.of none) ^ (k+1)
def rel (c : Code) : Set F := power '' {k | active c k}

theorem rel_finite (c : Code) : (rel c).Finite := by
  apply Set.Finite.image
  by_cases h : (c.eval 0).Dom
  · obtain ⟨k,hk⟩ := support c h
    exact ((Set.finite_singleton (k+1)).insert k).subset (fun j hj => (hk j).mp hj)
  · exact Set.finite_empty.subset (fun j hj => (h ((halts_iff c).mpr ⟨j,hj.1⟩)).elim)

theorem killed {c : Code} (h : (c.eval 0).Dom) :
    Subsingleton (PresentedGroup (rel c)) := by
  obtain ⟨k,hk⟩ := support c h
  let g := (of none : PresentedGroup (rel c))
  have kill (j) (hj : j = k ∨ j = k+1) : g ^ (j+1) = 1 := by
    have h' : mk (rel c) (power j) = 1 := one_of_mem ⟨j,(hk j).mpr hj,rfl⟩
    rw [power,map_pow] at h'
    exact h'
  have h' := kill (k+1) (Or.inr rfl)
  rw [pow_succ,kill k (Or.inl rfl),one_mul] at h'
  have e : MonoidHom.id (PresentedGroup (rel c)) = 1 := by
    apply PresentedGroup.ext
    rintro (_|i)
    · exact h'
    · exact i.elim
  have ee (x : PresentedGroup (rel c)) : x = 1 := DFunLike.congr_fun e x
  exact ⟨fun x y => (ee x).trans (ee y).symm⟩

theorem survives {c : Code} (h : ¬(c.eval 0).Dom) (i : Option Empty) :
    ¬IsOfFinOrder (of i : PresentedGroup (rel c)) := by
  let f : Option Empty → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have hf : ∀ r ∈ rel c, FreeGroup.lift f r = 1 := by
    rintro r ⟨j,hj,_⟩
    exact (h ((halts_iff c).mpr ⟨j,hj.1⟩)).elim
  intro ho
  obtain ⟨m,hm,he⟩ := ho.exists_pow_eq_one
  have t := congrArg (toGroup hf) he
  rw [map_pow,toGroup.of,map_one] at t
  have ft : IsOfFinOrder (f i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,t⟩
  have ee := congrArg Multiplicative.toAdd ((isOfFinOrder_iff_eq_one _).mp ft)
  exact one_ne_zero (α:=ℤ) ee

theorem promise (c : Code) : Promise (rel c) := by
  by_cases h : (c.eval 0).Dom
  · exact Or.inl (killed h)
  · exact Or.inr (survives h)

theorem trivial_iff (c : Code) : Subsingleton (PresentedGroup (rel c)) ↔ (c.eval 0).Dom := by
  refine ⟨fun h => ?_,killed⟩
  by_contra nh
  apply survives nh none
  rw [Subsingleton.elim (of none : PresentedGroup (rel c)) 1]
  exact IsOfFinOrder.one

abbrev family (j : Bool) (c : Code) := System (rel c) j Empty
def fromHalting : Realizes (fun c : Code => (c.eval 0).Dom)
    (fun _ => True) (family true) (family false) :=
  ⟨id, Computable.id, fun _ => trivial, fun c => (iso_iff Empty (promise c)).trans (trivial_iff c)⟩

theorem predicate_threshold (ε : ℝ) :
    Solves (fun _ : Code => True) (fun c z =>
       |decode z - Gap.distance (family true c) (family false c)| ≤ ε) ↔ 1 / 2 ≤ ε :=
  closed_error_iff fromHalting (ComputablePred.halting_problem 0) ε

theorem predicate_strict :
    ¬ Solves (fun _ : Code => True) (fun c z =>
       |decode z - Gap.distance (family true c) (family false c)| < 1 / 2) :=
  no_approx_of_halting 0 fromHalting

end Switch.Hardness
