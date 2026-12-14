import History
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace GroupCutoff.Strategy.Exchange
variable {n d : ℕ} {U B A C : Items n} {ps : List (Items n)}

/-- B is given positive. Only the later positive pools ps are charged.
U has already excluded every site appearing in a negative query. -/
def NearestIn (keep : Items n → Bool) (U B : Items n) (d : ℕ) (ps : List (Items n)) (A C : Items n) : Prop :=
  A ∈ family U d (B :: ps) ∧ 1 < (A ∩ B).card ∧ keep A = true ∧
  C ∈ family U d (B :: ps) ∧ (C ∩ B).card = 1 ∧
  ∀ L ∈ family U d (B :: ps), 1 < (L ∩ B).card →
  keep L = true → ∀ R ∈ family U d (B :: ps), (R ∩ B).card = 1 →
    (A \ C).card ≤ (L \ R).card

variable {keep : Items n → Bool}

theorem exists_nearest
    (multi : ∃ A ∈ family U d (B :: ps), 1 < (A ∩ B).card ∧ keep A = true)
    (single : ∃ C ∈ family U d (B :: ps), (C ∩ B).card = 1) :
    ∃ A C, NearestIn keep U B d ps A C := by
  let F := family U d (B :: ps)
  let P := (F.filter fun L => 1 < (L ∩ B).card ∧ keep L = true) ×ˢ (F.filter fun R => (R ∩ B).card = 1)
  obtain ⟨a, ha, ma⟩ := multi
  obtain ⟨c, hc, sc⟩ := single
  have nz : P.Nonempty := ⟨(a,c),mem_product.mpr
    ⟨mem_filter.mpr ⟨ha,ma⟩,mem_filter.mpr ⟨hc,sc⟩⟩⟩
  obtain ⟨⟨x,y⟩,h,opt⟩ := exists_min_image P (fun p => (p.1 \ p.2).card) nz
  obtain ⟨u,v⟩ := mem_product.mp h
  obtain ⟨xu,xc⟩ := mem_filter.mp u
  obtain ⟨yv,yc⟩ := mem_filter.mp v
  exact ⟨x,y,xu,xc.1,xc.2,yv,yc,fun L l m kl R r s =>
    opt (L,R) (mem_product.mpr ⟨mem_filter.mpr ⟨l,m,kl⟩,mem_filter.mpr ⟨r,s⟩⟩)⟩

/-- A competing input in the other child, differing from A by replacing a. -/
def Escape (keep : Items n → Bool) (U B : Items n) (d : ℕ) (ps : List (Items n))
    (A : Items n) (a : Fin n) : Prop :=
  ∃ T ∈ family U d (B :: ps), 1 < (T ∩ B).card ∧ keep T = false ∧ A \ T = {a}

/-- Blocking a one-site exchange needs a paid query private to a and missing x. -/
theorem blocker (near : NearestIn keep U B d ps A C) (gap : 1 < (A \ C).card)
    {a x : Fin n} (ha : a ∈ A \ C) (hx : x ∈ C \ A)
    (closed : ¬ Escape keep U B d ps A a) :
    ∃ q ∈ ps, A ∩ q = {a} ∧ x ∉ q := by
  obtain ⟨am,many,ka,cm,one,best⟩ := near
  obtain ⟨au,ac,hits⟩ := (family_iff _ _ _ _).mp am
  obtain ⟨cu,_,_⟩ := (family_iff _ _ _ _).mp cm
  obtain ⟨aa,_⟩ := mem_sdiff.mp ha
  obtain ⟨xc,xa⟩ := mem_sdiff.mp hx
  let T := insert x (A.erase a)
  have tu : T ⊆ U := insert_subset (cu xc) (Subset.trans (erase_subset _ _) au)
  have tc : T.card = d := by
    have xo : x ∉ A.erase a := fun m => xa (erase_subset _ _ m)
    have pos := card_pos.mpr (show A.Nonempty from ⟨a,aa⟩)
    rw [show T = insert x (A.erase a) from rfl,card_insert_of_notMem xo,card_erase_of_mem aa]
    omega
  have liveB : (T ∩ B).Nonempty := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    by_cases ia : i = a
    · have ja : j ≠ a := by subst i; exact ne.symm
      exact ⟨j,mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ja,(mem_inter.mp hj).1⟩),
        (mem_inter.mp hj).2⟩⟩
    · exact ⟨i,mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ia,(mem_inter.mp hi).1⟩),
        (mem_inter.mp hi).2⟩⟩
  have impossible : T ∉ family U d (B :: ps) := by
    intro t
    have eq : A \ T = {a} := by
      ext y
      rw [mem_sdiff,mem_singleton]
      constructor
      · rintro ⟨ay,yt⟩
        by_contra ne
        exact yt (mem_insert_of_mem (mem_erase.mpr ⟨ne,ay⟩))
      · rintro rfl
        exact ⟨aa,fun h => (mem_insert.mp h).elim (fun e => xa (e ▸ aa))
          (fun e => (mem_erase.mp e).1 rfl)⟩
    by_cases m : 1 < (T ∩ B).card
    · have kt : keep T = true := by
        cases v : keep T with
        | false => exact False.elim (closed ⟨T,t,m,v,eq⟩)
        | true => rfl
      have ss : T \ C ⊆ (A \ C).erase a := by
        intro y z
        obtain ⟨yt,yc⟩ := mem_sdiff.mp z
        rcases mem_insert.mp yt with e | e
        · subst y; exact False.elim (yc xc)
        obtain ⟨neq,ay⟩ := mem_erase.mp e
        exact mem_erase.mpr ⟨neq,mem_sdiff.mpr ⟨ay,yc⟩⟩
      exact (not_lt_of_ge (best T t m kt C cm one)) ((card_le_card ss).trans_lt
        (card_erase_lt_of_mem ha))
    · have pos := card_pos.mpr liveB
      have low := best A am many ka T t (by omega)
      rw [eq,card_singleton] at low
      omega
  obtain ⟨q,hq,miss⟩ : ∃ q ∈ ps, Disjoint T q := by
    by_contra! all
    apply impossible
    refine (family_iff _ _ _ _).mpr ⟨tu,tc,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨i,hi⟩ := liveB
      exact not_disjoint_iff.mpr ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
    · exact all q h
  have unique : ∀ y ∈ A ∩ q, y = a := by
    intro y h
    obtain ⟨ya,yq⟩ := mem_inter.mp h
    by_contra ne
    exact disjoint_left.mp miss (mem_insert_of_mem (mem_erase.mpr ⟨ne,ya⟩)) yq
  obtain ⟨y,ya,yq⟩ := not_disjoint_iff.mp (hits q (List.mem_cons_of_mem _ hq))
  have yy := mem_inter.mpr ⟨ya,yq⟩
  have eq : A ∩ q = {a} := by
    ext z
    rw [mem_singleton]
    exact ⟨unique z,fun e => by rw [e,← unique y yy];exact yy⟩
  exact ⟨q,hq,eq,fun xq => disjoint_left.mp miss (mem_insert_self _ _) xq⟩

def rows (ps : List (Items n)) (A : Items n) (a : Fin n) :=
  ps.toFinset.filter fun q => A ∩ q = {a}

def weak (ps : List (Items n)) (A C : Items n) :=
  (A \ C).filter fun a => (rows ps A a).card < 2

theorem escape_of_weak (near : NearestIn keep U B d ps A C) (gap : 1 < (A \ C).card)
    {a : Fin n} (w : a ∈ weak ps A C) : Escape keep U B d ps A a := by
  obtain ⟨ha,hlt⟩ := mem_filter.mp w
  by_contra closed
  have ac := ((family_iff _ _ _ _).mp near.1).2.1
  obtain ⟨_,cc,hit⟩ := (family_iff _ _ _ _).mp near.2.2.2.1
  have cg := (card_sdiff_comm (ac.trans cc.symm)) ▸ gap
  have cp : 0 < (C \ A).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp cp
  obtain ⟨q,hq,aq,_⟩ := blocker near gap ha hx closed
  obtain ⟨y,yc,yq⟩ := not_disjoint_iff.mp (hit q (List.mem_cons_of_mem _ hq))
  have ya : y ∉ A := by
      intro h
      have yy := mem_inter.mpr ⟨h,yq⟩
      rw [aq,mem_singleton] at yy
      exact (mem_sdiff.mp ha).2 (yy ▸ yc)
  obtain ⟨r,hr,ar,yr⟩ := blocker near gap ha (mem_sdiff.mpr ⟨yc,ya⟩) closed
  apply (not_le_of_gt hlt)
  exact one_lt_card.mpr ⟨q,mem_filter.mpr ⟨List.mem_toFinset.mpr hq,aq⟩,
      r,mem_filter.mpr ⟨List.mem_toFinset.mpr hr,ar⟩,fun e => yr (e ▸ yq)⟩

theorem charge (ps : List (Items n)) (A C : Items n) :
    2 * (A \ C).card ≤ ps.toFinset.card + 2 * (weak ps A C).card := by
  let D := (A \ C) \ weak ps A C
  have dis : (↑D : Set (Fin n)).PairwiseDisjoint (rows ps A) := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro q f g
    have eq := (mem_filter.mp f).2.symm.trans (mem_filter.mp g).2
    exact ne (singleton_inj.mp eq)
  have inc : D.biUnion (rows ps A) ⊆ ps.toFinset :=
    biUnion_subset_iff_forall_subset.mpr fun _ _ => filter_subset _ _
  have two : ∀ a ∈ D, 2 ≤ (rows ps A a).card := by
    intro a ha
    obtain ⟨u,v⟩ := mem_sdiff.mp ha
    exact le_of_not_gt fun small => v (mem_filter.mpr ⟨u,small⟩)
  have bound : 2 * D.card ≤ ps.toFinset.card := by
    calc
      2 * D.card = ∑ _a ∈ D, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ D, (rows ps A a).card := Finset.sum_le_sum two
      _ = (D.biUnion (rows ps A)).card := (card_biUnion dis).symm
      _ ≤ ps.toFinset.card := card_le_card inc
  have sub : weak ps A C ⊆ A \ C := filter_subset _ _
  have sz : D.card = (A \ C).card - (weak ps A C).card := card_sdiff_of_subset sub
  omega

/-- With the full class, a distance-k gap costs at least 2k distinct paid positives. -/
theorem paid (near : NearestIn (fun _ => true) U B d ps A C)
    (gap : 1 < (A \ C).card) : 2 * (A \ C).card ≤ ps.toFinset.card := by
  have e : weak ps A C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a h
    obtain ⟨_,_,_,f,_⟩ := escape_of_weak near gap h
    contradiction
  simpa [e] using charge ps A C

/-- On a positive continuation, at most one missing private pair can be
paid for by the sibling, since the query must hit A in exactly that site. -/
theorem positive (Q : Items n)
    (near : NearestIn (fun T => decide (¬ Disjoint T Q)) U B d ps A C)
    (gap : 1 < (A \ C).card) : 2 * (A \ C).card ≤ ps.toFinset.card + 2 := by
  obtain ⟨y,ya,yq⟩ := not_disjoint_iff.mp (of_decide_eq_true near.2.2.1)
  have sub : weak ps A C ⊆ {y} := by
    intro a w
    obtain ⟨T,_,_,f,eq⟩ := escape_of_weak near gap w
    have dis : Disjoint T Q := by simpa using f
    have ymem := mem_sdiff.mpr (show y ∈ A ∧ y ∉ T from
      ⟨ya,fun yt => disjoint_left.mp dis yt yq⟩)
    rw [eq,mem_singleton] at ymem
    exact mem_singleton.mpr ymem.symm
  have small := card_le_card sub
  rw [card_singleton] at small
  have cost := charge ps A C
  omega
end GroupCutoff.Strategy.Exchange
