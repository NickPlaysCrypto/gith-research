import Fibre
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset
namespace GroupCutoff.Strategy.Global
variable {n d q : ℕ} {A U y : Items n} {Y : Finset (Items n)} {ps : List (Items n)}

def unmet (ps : List (Items n)) (y : Items n) := ps.toFinset.filter fun p => Disjoint y p

def hits (C : Items n) (P : Finset (Items n)) := ∀ p ∈ P, ¬ Disjoint C p

def incidence (K : Type) [Field K] (A : Items n) (P : Finset (Items n)) :
    Matrix (↥P) (↥A) K := Matrix.of fun p i => if i.val ∈ p.val then 1 else 0

/-- An inclusion-minimal cover gives a square identity submatrix. -/
theorem rank_cover (K : Type) [Field K] {P : Finset (Items n)} (h : hits A P) :
    ∃ C ⊆ A, hits C P ∧ C.card ≤ (incidence K A P).rank := by
  classical
  let S := A.powerset.filter fun C => hits C P
  have nz : S.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨C,cs,low⟩ := exists_min_image S card nz
  obtain ⟨cp,ch⟩ := mem_filter.mp cs
  have ca := mem_powerset.mp cp
  have privateRow : ∀ i : ↥C, ∃ p : ↥P, ∀ j : ↥C, j.val ∈ p.val ↔ i = j := by
    intro i
    have bad : ¬ hits (C.erase i.val) P := by
      intro ok
      have e : C.erase i.val ∈ S :=
        mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans ca),ok⟩
      exact (not_lt_of_ge (low _ e)) (card_erase_lt_of_mem i.property)
    unfold hits at bad
    push Not at bad
    obtain ⟨p,pp,miss⟩ := bad
    have eq : ∀ j ∈ C, j ∈ p → i.val = j := by
      intro j jc jp
      by_contra ne
      exact disjoint_left.mp miss (mem_erase.mpr ⟨Ne.symm ne,jc⟩) jp
    obtain ⟨x,xc,xp⟩ := not_disjoint_iff.mp (ch p pp)
    refine ⟨⟨p,pp⟩,fun j => ⟨fun a => Subtype.ext (eq _ j.property a),?_⟩⟩
    rintro rfl
    change i.val ∈ p
    rwa [eq x xc xp]
  choose pivot hp using privateRow
  let col : ↥C → ↥A := fun i => ⟨i.val,ca i.property⟩
  have id : (incidence K A P).submatrix pivot col = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change (if j.val ∈ (pivot i).val then (1:K) else 0) = _
    simp only [hp i j]
  have bound := Matrix.rank_submatrix_le (incidence K A P) pivot col
  rw [id,Matrix.rank_one,Fintype.card_coe] at bound
  exact ⟨C,ca,ch,bound⟩

/-- For |A| = d this equals the ordinary replacement distance |y|. -/
def distance (A : Items n) (d : ℕ) (y : Items n) := A.card + y.card - d

def load (A : Items n) (d q : ℕ) (cost : Items n → ℕ) (y : Items n) :=
  (A.card - cost y - q).choose (distance A d y)

def eligible (A U : Items n) (d : ℕ) (ps : List (Items n)) (y : Items n) :=
  y ⊆ U \ A ∧ y.card ≤ d ∧ d < A.card + y.card ∧ hits A (unmet ps y)

theorem count_fibre (au : A ⊆ U) (tag : eligible A U d ps y)
    {C T : Items n} (ca : C ⊆ A) (ch : hits C (unmet ps y))
    {b : ℕ} (cb : C.card ≤ b) (ta : T ⊆ A) (tq : T.card ≤ q) :
    (A.card - b - q).choose (distance A d y) ≤
      (pool (family U d ps) A y T).card := by
  obtain ⟨ys,yd,proper,_⟩ := tag
  obtain ⟨yu,ya⟩ := subset_sdiff.mp ys
  let k := distance A d y
  have kpos : 0 < k := Nat.sub_pos_of_lt proper
  have sz : A.card - b - q ≤ (A \ (C ∪ T)).card := by
    rw [card_sdiff_of_subset (union_subset ca ta)]
    have h := card_union_le C T
    omega
  apply (Nat.choose_le_choose k sz).trans
  rw [← card_powersetCard]
  let candidate := fun D : Items n => (A \ D) ∪ y
  have inverse : ∀ D ⊆ A, A \ candidate D = D := by
    intro D da
    ext i
    simp only [candidate,mem_sdiff,mem_union]
    constructor
    · exact fun ⟨ia,u⟩ => by by_contra v; exact u (Or.inl ⟨ia,v⟩)
    · intro h
      exact ⟨da h,fun u => u.elim (fun r => r.2 h) (fun r => disjoint_left.mp ya r (da h))⟩
  apply card_le_card_of_injOn candidate
  · intro D h
    obtain ⟨sub,size⟩ := mem_powersetCard.mp h
    have da := sub.trans sdiff_subset
    have preserve : C ∪ T ⊆ A \ D := by
      intro i ic
      exact mem_sdiff.mpr ⟨union_subset ca ta ic,
        fun id => (mem_sdiff.mp (sub id)).2 ic⟩
    have csize : (candidate D).card = d := by
      rw [show candidate D = (A \ D) ∪ y from rfl,
        card_union_of_disjoint (Disjoint.mono_left sdiff_subset ya.symm),
        card_sdiff_of_subset da,size]
      unfold k distance
      omega
    have fm : candidate D ∈ family U d ps := by
      refine (family_iff _ _ _ _).mpr ⟨union_subset (sdiff_subset.trans au) yu,csize,?_⟩
      intro p hp miss
      have yp := Disjoint.mono_left (show y ⊆ candidate D from subset_union_right) miss
      have cp : C ⊆ candidate D := (subset_union_left.trans preserve).trans subset_union_left
      exact ch p (mem_filter.mpr ⟨List.mem_toFinset.mpr hp,yp⟩) (Disjoint.mono_left cp miss)
    have e : candidate D \ A = y := by
      ext i
      simp only [candidate,mem_sdiff,mem_union]
      exact ⟨fun h => h.1.elim (fun z => False.elim (h.2 z.1)) id,
        fun v => ⟨Or.inr v, disjoint_left.mp ya v⟩⟩
    have miss : ¬ A ⊆ candidate D := by
      rw [← sdiff_nonempty,inverse D da]
      exact card_pos.mp (size.symm ▸ kpos)
    exact mem_filter.mpr ⟨fm,e,miss,(subset_union_right.trans preserve).trans subset_union_left⟩
  · intro D hd E he eq
    have da := (mem_powersetCard.mp hd).1.trans sdiff_subset
    have ea := (mem_powersetCard.mp he).1.trans sdiff_subset
    exact (inverse D da).symm.trans ((congrArg (fun x => A \ x) eq).trans (inverse E ea))

theorem cover_robust (au : A ⊆ U) (ok : ∀ y ∈ Y, eligible A U d ps y)
    (q : ℕ) (cost : Items n → ℕ)
    (cert : ∀ y ∈ Y, ∃ C ⊆ A, hits C (unmet ps y) ∧ C.card ≤ cost y) :
    Robust (family U d ps) A Y q (load A d q cost) := by
  intro y hy T ta tq
  obtain ⟨_,ca,ch,cb⟩ := cert y hy
  exact count_fibre au (ok _ hy) ca ch cb ta tq

noncomputable def price (K : Type) [Field K] (A : Items n) (ps : List (Items n)) (y : Items n) :=
  (incidence K A (unmet ps y)).rank

theorem rank_robust (K : Type) [Field K] (au : A ⊆ U)
    (ok : ∀ y ∈ Y, eligible A U d ps y) (q : ℕ) :
    Robust (family U d ps) A Y q (load A d q (price K A ps)) :=
  cover_robust au ok q _ fun y hy => rank_cover K (ok y hy).2.2.2

theorem rank_bound (K : Type) [Field K] (au : A ⊆ U)
    (ok : ∀ y ∈ Y, eligible A U d ps y) (q : ℕ)
    (s : Strategy n) (correct : solves s (family U d ps)) :
    2^q * (∑ y ∈ Y, load A d q (price K A ps) y) ≤ 2^s.height :=
  robust_bound s correct (rank_robust K au ok q)

end GroupCutoff.Strategy.Global
