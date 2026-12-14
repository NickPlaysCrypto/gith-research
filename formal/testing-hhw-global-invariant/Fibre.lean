import History
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {F Y : Finset (Items n)} {A : Items n} {q : ℕ} {w : Items n → ℕ}

/-- Each input omits a point of A. The tag y records exactly its exterior.
U is the set of interior sites the adversary has committed to retain. -/
def pool (F : Finset (Items n)) (A y U : Items n) : Finset (Items n) :=
  F.filter fun X => X \ A = y ∧ ¬ A ⊆ X ∧ U ⊆ X

def Robust (F : Finset (Items n)) (A : Items n) (Y : Finset (Items n))
    (q : ℕ) (w : Items n → ℕ) :=
  ∀ y ∈ Y, ∀ U ⊆ A, U.card ≤ q → w y ≤ (pool F A y U).card

def solves (s : Strategy n) (F : Finset (Items n)) :=
  ∀ X ∈ F, s.result X = X

theorem total (cert : Robust F A Y q w) : ∑ y ∈ Y, w y ≤ F.card := by
  let f := fun y => pool F A y ∅
  have separate : (↑Y : Set (Items n)).PairwiseDisjoint f := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ h g =>
      ne ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp g).2.1)
  calc
    _ ≤ ∑ y ∈ Y, (f y).card := sum_le_sum fun y hy =>
        cert y hy ∅ (empty_subset _) (by simp)
    _ = (Y.biUnion f).card := (card_biUnion separate).symm
    _ ≤ F.card := card_le_card (biUnion_subset_iff_forall_subset.mpr
      fun _ _ => filter_subset _ _)

theorem force (cert : Robust F A Y (q+1) w) {Q : Items n} (hit : ¬ Disjoint A Q) :
    Robust (F.filter fun X => ¬ Disjoint X Q) A Y q w := by
  obtain ⟨a,aa,aq⟩ := not_disjoint_iff.mp hit
  intro y hy U ua sz
  have sz' : (insert a U).card ≤ q+1 := (card_insert_le ..).trans (Nat.succ_le_succ sz)
  apply (cert y hy (insert a U) (insert_subset aa ua) sz').trans
  apply card_le_card
  intro X m
  obtain ⟨xf,tag,miss,ins⟩ := mem_filter.mp m
  obtain ⟨ax,ux⟩ := insert_subset_iff.mp ins
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨xf,not_disjoint_iff.mpr ⟨a,ax,aq⟩⟩,tag,miss,ux⟩

theorem by_tag (cert : Robust F A Y q w) {Q : Items n} (off : Disjoint A Q)
    (b : Prop → Prop) [DecidablePred (fun X : Items n => b (Disjoint X Q))] :
    Robust (F.filter fun X => b (Disjoint X Q)) A
           (Y.filter fun y => b (Disjoint y Q)) q w := by
  intro y hy U ua size
  obtain ⟨yy,byq⟩ := mem_filter.mp hy
  apply (cert y yy U ua size).trans
  apply card_le_card
  intro X m
  obtain ⟨xf,tag,miss,ux⟩ := mem_filter.mp m
  have eq : Disjoint X Q ↔ Disjoint y Q := by
    rw [← tag]
    refine ⟨fun d => Disjoint.mono_left sdiff_subset d,fun d => ?_⟩
    exact disjoint_left.mpr fun x xX xQ =>
      disjoint_left.mp d (mem_sdiff.mpr ⟨xX,fun xA => disjoint_left.mp off xA xQ⟩) xQ
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨xf,(congrArg b (propext eq)).symm ▸ byq⟩,tag,miss,ux⟩

theorem terminal (cert : Robust F A Y (q+1) w) {X : Items n} (ok : solves (leaf X) F) :
    ∑ y ∈ Y, w y = 0 := by
  apply sum_eq_zero
  intro y hy
  by_contra nz
  have get : ∀ U ⊆ A, U.card ≤ q+1 → ¬ A ⊆ X ∧ U ⊆ X := by
    intro U ua size
    obtain ⟨R,h⟩ := card_pos.mp ((Nat.pos_of_ne_zero nz).trans_le (cert y hy U ua size))
    obtain ⟨rf,_,miss,ur⟩ := mem_filter.mp h
    have e : X = R := ok R rf
    rw [e]
    exact ⟨miss,ur⟩
  obtain ⟨a,h⟩ := sdiff_nonempty.mpr (get ∅ (empty_subset _) (by simp)).1
  obtain ⟨aa,ax⟩ := mem_sdiff.mp h
  exact ax ((get {a} (singleton_subset_iff.mpr aa) (by simp)).2 (mem_singleton_self _))

theorem children {Q : Items n} {l r : Strategy n} (ok : solves (test Q l r) F) :
    solves l (F.filter fun X => Disjoint X Q) ∧
    solves r (F.filter fun X => ¬ Disjoint X Q) := by
  constructor
  · intro X m
    obtain ⟨f,d⟩ := mem_filter.mp m
    simpa only [result, if_pos d] using ok X f
  · intro X m
    obtain ⟨f,d⟩ := mem_filter.mp m
    simpa only [result, if_neg d] using ok X f

/-- A single potential valid for arbitrary adaptive OR trees. Interior tests
spend a round, exterior tests partition the tags without losing their weight. -/
theorem robust_bound (s : Strategy n) (ok : solves s F) (cert : Robust F A Y q w) :
    2^q * (∑ y ∈ Y, w y) ≤ 2^s.height := by
  induction s generalizing F Y q with
  | leaf X =>
    cases q with
    | zero => simpa using (total cert).trans (family_capacity (leaf X) F ok)
    | succ q => simp [terminal cert ok]
  | test Q l r il ir =>
    obtain ⟨left,right⟩ := children ok
    have lo : (2:ℕ)^l.height ≤ 2^max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have hi : (2:ℕ)^r.height ≤ 2^max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right ..)
    by_cases off : Disjoint A Q
    · have a := (il left (by_tag cert off (fun p => p))).trans lo
      have b := (ir right (by_tag cert off Not)).trans hi
      rw [← sum_filter_add_sum_filter_not Y (fun y => Disjoint y Q) w,
          Nat.mul_add,height,pow_succ]
      omega
    · cases q with
      | zero => simpa using (total cert).trans (family_capacity (test Q l r) F ok)
      | succ q =>
        have a := (ir right (force cert off)).trans hi
        rw [height,pow_succ,pow_succ, Nat.mul_right_comm]
        exact Nat.mul_le_mul_right 2 a
end GroupCutoff.Strategy.Global
