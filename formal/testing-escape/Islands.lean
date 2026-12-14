import Overlap
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h a e : ℕ} {U A D Q X : Items n} {ps : Finset (Items n)}
  {s : Strategy n} {x : Fin n}

/-- Disjoint unresolved positive pools and fixed representatives of retired pools. -/
structure Islands (U A : Items n) (ps : Finset (Items n)) : Prop where
  fixed : A ⊆ U
  live : ∀ p ∈ ps, p ⊆ U
  wide : ∀ p ∈ ps, 3 ≤ p.card
  avoid : ∀ p ∈ ps, Disjoint p A
  apart : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Disjoint p q

def fitsIslands (U A : Items n) (ps : Finset (Items n)) (d : ℕ) (X : Items n) :=
  X ⊆ U ∧ X.card = d ∧ A ⊆ X ∧ ∀ p ∈ ps, ¬ Disjoint X p

def atIslands (s : Strategy n) (U A : Items n) (ps : Finset (Items n)) (d : ℕ) :=
  ∀ X, fitsIslands U A ps d X → s.result X = X

def avoidsAll (Q A : Items n) (ps : Finset (Items n)) :=
  Disjoint Q A ∧ ∀ p ∈ ps, Disjoint Q p

theorem island_bound (v : Islands U A ps) (ok : atIslands s U A ps d)
    (sz : a = A.card + ps.card) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) : ps.card + 3*(d-a) ≤ s.height := by
  let L := ps.toList ++ A.toList.map fun x => ({x} : Items n)
  have sol : feasible U d s.height L := by
    refine ⟨s,le_rfl,?_⟩
    intro X m
    obtain ⟨xu,xd,hits⟩ := (family_iff ..).mp m
    refine ok X ⟨xu,xd,?_,fun p mp =>
      hits p (List.mem_append.mpr (Or.inl (mem_toList.mpr mp)))⟩
    intro i ia
    have := hits {i} (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨i,mem_toList.mpr ia,rfl⟩)))
    simpa using this
  have rest : keepRows A L = ps.toList := by
    unfold keepRows L
    rw [List.filter_append]
    have first : (ps.toList.filter (fun p => decide (Disjoint A p))) = ps.toList := by
      apply List.filter_eq_self.mpr
      exact fun p mp => decide_eq_true (v.avoid p (mem_toList.mp mp)).symm
    rw [first]
    have last : ((A.toList.map fun x => ({x} : Items n)).filter
        (fun p => decide (Disjoint A p))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p m
      obtain ⟨mp,off⟩ := List.mem_filter.mp m
      obtain ⟨i,ia,rfl⟩ := List.mem_map.mp mp
      exact disjoint_left.mp (of_decide_eq_true off) (mem_toList.mp ia) (mem_singleton_self _)
    rw [last,List.append_nil]
  have wide : ∀ p ∈ ps.toList, 2 ≤ ((U \ A) ∩ p).card := by
    intro p m
    have mp := mem_toList.mp m
    rw [inter_eq_right.mpr (subset_sdiff.mpr ⟨v.live p mp,v.avoid p mp⟩)]
    exact le_trans (by decide : 2 ≤ 3) (v.wide p mp)
  obtain ⟨cs,w,g,k⟩ := paint_all wide
  rw [length_toList] at k
  have := mixed_bound v.fixed w.1 (ps := L) (by rwa [rest]) (a := a) (by omega)
    ad room lower sol
  omega

/-- Prefix budget. e counts negative answers plus questions answered
positively by an already fixed representative. -/
theorem island_pressure (v : Islands U A ps) (ok : atIslands s U A ps d)
    (sz : a = A.card + ps.card) (ad : a < d) (ea : e ≤ a)
    (space : 3*d+2 ≤ U.card + 2*e)
    (budget : a+A.card+e+s.height+1 ≤ 3*d) (lower : row n (d-a)) :
    e < a ∧ 0 < s.height := by
  have := island_bound v ok sz ad (by omega) lower
  omega

theorem retire (v : Islands U A ps) (m : D ∈ ps) (xd : x ∈ D) :
    Islands U (insert x A) (ps.erase D) := by
  refine ⟨insert_subset (v.live D m xd) v.fixed,
    fun p mp => v.live p (mem_erase.mp mp).2,
    fun p mp => v.wide p (mem_erase.mp mp).2,?_,
    fun p mp q mq => v.apart p (mem_erase.mp mp).2 q (mem_erase.mp mq).2⟩
  intro p mp
  obtain ⟨ne,hp⟩ := mem_erase.mp mp
  exact disjoint_insert_right.mpr ⟨disjoint_right.mp (v.apart p hp D m ne) xd,v.avoid p hp⟩

theorem retired_input (_m : D ∈ ps) (xd : x ∈ D)
    (f : fitsIslands U (insert x A) (ps.erase D) d X) : fitsIslands U A ps d X := by
  obtain ⟨xu,sz,sub,g⟩ := f
  obtain ⟨xx,a⟩ := insert_subset_iff.mp sub
  refine ⟨xu,sz,a,?_⟩
  intro p mp
  by_cases eq : p = D
  · subst p; exact not_disjoint_iff.mpr ⟨x,xx,xd⟩
  exact g p (mem_erase.mpr ⟨eq,mp⟩)


theorem negative_islands (v : Islands U A ps) (off : avoidsAll Q A ps) :
    Islands (U \ Q) A ps :=
  ⟨subset_sdiff.mpr ⟨v.fixed,off.1.symm⟩,
    fun p m => subset_sdiff.mpr ⟨v.live p m,(off.2 p m).symm⟩,v.wide,v.avoid,v.apart⟩

theorem fresh_islands (v : Islands U A ps) (off : avoidsAll Q A ps) (big : 3 ≤ (U ∩ Q).card) :
    U ∩ Q ∉ ps ∧ Islands U A (insert (U ∩ Q) ps) := by
  have dis : ∀ p ∈ ps, Disjoint (U ∩ Q) p :=
    fun p m => Disjoint.mono_left inter_subset_right (off.2 p m)
  constructor
  · intro m
    have th : U ∩ Q = ∅ := disjoint_self.mp (dis _ m)
    rw [th,card_empty] at big
    omega
  refine ⟨v.fixed,?_,?_,?_,?_⟩
  · intro p mp
    rcases mem_insert.mp mp with rfl|m
    · exact inter_subset_left
    exact v.live p m
  · simpa using And.intro big v.wide
  · intro p mp
    rcases mem_insert.mp mp with rfl|m
    · exact Disjoint.mono_left inter_subset_right off.1
    exact v.avoid p m
  · intro p mp q mq ne
    rcases mem_insert.mp mp with rfl|m <;> rcases mem_insert.mp mq with rfl|k
    · contradiction
    · exact dis _ k
    · exact (dis _ m).symm
    exact v.apart _ m _ k ne

theorem island_witness (v : Islands U A ps) :
    ∃ X, fitsIslands U A ps (A.card + ps.card) X := by
  induction ps using Finset.induction_on generalizing A with
  | empty => exact ⟨A,v.fixed,by simp,Subset.refl _,by simp⟩
  | @insert p ps fresh ih =>
    have m : p ∈ insert p ps := mem_insert_self ..
    obtain ⟨i,ip⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (v.wide p m))
    have w := retire v m ip
    rw [erase_insert fresh] at w
    obtain ⟨X,hx⟩ := ih w
    rw [card_insert_of_notMem (disjoint_left.mp (v.avoid _ m) ip)] at hx
    refine ⟨X,retired_input (x := i) m ip ?_⟩
    rwa [card_insert_of_notMem fresh,erase_insert fresh,
      show A.card + (ps.card+1) = A.card + 1 + ps.card by omega]

end GroupCutoff.Strategy.Global
