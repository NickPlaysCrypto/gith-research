import Seven
import Joint

open Finset
namespace GroupCutoff.Strategy.Profile
variable {n : ℕ} {U : Items n} {ps : List (Items n)}

def vacant : ℕ → ℕ → Profile
  | 0, m => one m
  | r+1, m => node (vacant r m) (vacant r 0)

def triples : ℕ → ℕ → Profile
  | 0, m => one m
  | r+1, m => node (triples r (m-3)) (vacant r 3)

theorem tab_vacant (miss : ∀ p ∈ ps, Disjoint U p) :
    tab U ps = vacant ps.length U.card := by
  induction ps generalizing U with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp miss
    rw [tab,List.length_cons,vacant,sdiff_eq_self_of_disjoint head,
      disjoint_iff_inter_eq_empty.mp head,ih tail,ih (fun q _ => disjoint_empty_left q),card_empty]

theorem tab_triples (sep : ps.Pairwise Disjoint)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) :
    tab U ps = triples ps.length U.card := by
  induction ps generalizing U with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp width
    have eq : ∀ q ∈ ps, ((U \ p) ∩ q).card = 3 := by
      intro q m
      have a : (U \ p) ∩ q = U ∩ q := by
        ext i
        constructor
        · exact fun h => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
        · intro h
          obtain ⟨u,v⟩ := mem_inter.mp h
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨u,disjoint_right.mp (off q m) v⟩,v⟩
      rw [a,rest q m]
    have sub := card_inter_add_card_sdiff U p
    rw [tab,List.length_cons,triples,ih tail eq,
      tab_vacant (fun q m => Disjoint.mono_left inter_subset_right (off q m)),
      size,show (U \ p).card = U.card - 3 by omega]

theorem triples_mono (r : ℕ) {m M : ℕ} (le : m ≤ M) :
    Below (triples r m) (triples r M) := by
  have refl (w : Profile) : Below w w := by
    induction w with
    | one => exact le_rfl
    | node a b x y => exact And.intro x y
  induction r generalizing m M with
  | zero => exact le
  | succ r ih => exact And.intro (ih (Nat.sub_le_sub_right le 3)) (refl _)

theorem transfer_bad {d h m : ℕ} (sep : ps.Pairwise Disjoint)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (room : m ≤ U.card)
    (refute : Bad d h (triples ps.length m)) : ¬ feasible U d h ps := by
  intro can
  have incl := triples_mono ps.length room
  rw [← tab_triples sep width] at incl
  obtain ⟨V,vu,eq⟩ := shrink U ps incl
  obtain ⟨s,ht,ok⟩ := can
  refine refute ⟨n,V,ps,eq,s,ht,?_⟩
  intro X q
  obtain ⟨xs,c,hits⟩ := (family_iff ..).mp q
  exact ok _ ((family_iff ..).mpr ⟨xs.trans vu,c,hits⟩)

open Seven
/-- Any six pairwise disjoint positive triples and two or more extra live
sites, with seven marks in total, need at least fourteen further tests. -/
theorem six_triples_seven (sep : ps.Pairwise Disjoint) (len : ps.length = 6)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (room : 20 ≤ U.card) :
    ¬ feasible U 7 13 ps := by
  apply transfer_bad sep width room
  rw [len]
  exact bad66

theorem five_triples_six (sep : ps.Pairwise Disjoint) (len : ps.length = 5)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (room : 16 ≤ U.card) :
    ¬ feasible U 6 11 ps := by
  apply transfer_bad sep width room
  rw [len]
  exact bad22

/-- The one-negative branch of a disjoint triple scan, including one
free positive. All bounds are unconditional, with no induction hypothesis. -/
theorem scan_obstruction {d : ℕ} (low : 2 ≤ d) (high : d ≤ 7)
    (sep : ps.Pairwise Disjoint) (len : ps.length = d-1)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (room : 3*(d-1)+2 ≤ U.card) :
    ¬ feasible U d (2*d-1) ps := by
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · apply transfer_bad sep width room
    rw [len]
    exact cap (by decide +kernel)
  · apply transfer_bad sep width room
    rw [len]
    exact bad9
  · apply transfer_bad sep width room
    rw [len]
    exact bad0
  · apply transfer_bad sep width room
    rw [len]
    exact bad2
  · exact five_triples_six sep len width (by omega)
  · exact six_triples_seven sep len width room

end GroupCutoff.Strategy.Profile
