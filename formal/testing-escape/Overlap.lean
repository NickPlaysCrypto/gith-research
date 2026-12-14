import Trail
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d a h t : ℕ} {U Q A B : Items n} {ps : List (Items n)}

/-- Escape forces many rows to avoid ANY proposed set of fixed marks.
Only the avoiding rows need two live sites. -/
theorem escape_rows (au : A ⊆ U)
    (wide : ∀ p ∈ keepRows A ps, 2 ≤ (U ∩ p).card)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (sol : feasible U d h ps)
    (budget : t+h+2 ≤ 3*d) (late : 2*a+A.card < t+2) :
    a < A.card + (keepRows A ps).length := by
  by_contra! le
  have two : ∀ p ∈ keepRows A ps, 2 ≤ ((U \ A) ∩ p).card := by
    intro p m
    have off : Disjoint A p := of_decide_eq_true (List.mem_filter.mp m).2
    refine (wide p m).trans (card_le_card ?_)
    intro i mi
    obtain ⟨iu,ip⟩ := mem_inter.mp mi
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨iu,disjoint_right.mp off ip⟩,ip⟩
  obtain ⟨cs,v,g,k⟩ := paint_all two
  exact late.not_ge (mixed_escape au v.1 g (by omega) ad room lower sol budget)

/-- A single common point already excludes long enough histories. -/
theorem common_site {x : Fin n} (xu : x ∈ U) (hit : ∀ p ∈ ps, x ∈ p)
    (ad : 1 < d) (room : 3*(d-1)+3 ≤ U.card) (lower : row n (d-1))
    (sol : feasible U d h ps) (budget : t+h+2 ≤ 3*d) : t ≤ 1 := by
  by_contra! late
  have none : keepRows {x} ps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨m,off⟩ := List.mem_filter.mp hp
    exact disjoint_left.mp (of_decide_eq_true off) (mem_singleton_self _) (hit p m)
  have := escape_rows (a := 1) (singleton_subset_iff.mpr xu)
    (ps := ps) (by simp [none]) ad (by omega) lower sol budget (by simp; omega)
  simp [none] at this

theorem two_rows_survive {p q : Items n} (mp : p ∈ ps) (mq : q ∈ ps)
    (ne : p ≠ q) (hp : ¬Disjoint A p) (hq : ¬Disjoint A q) :
    (keepRows A ps).length+2 ≤ ps.length := by
  have lengths (xs : List (Items n)) :
      (keepRows A xs).length + (xs.filter fun R => !decide (Disjoint A R)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons R xs ih =>
      unfold keepRows at *
      by_cases off : Disjoint A R <;> simp [off] at * <;> omega
  have e := lengths ps
  let rest := ps.filter fun R => !decide (Disjoint A R)
  have a1 : p ∈ rest := List.mem_filter.mpr ⟨mp,by simp [hp]⟩
  have a2 : q ∈ rest.erase p := (List.mem_erase_of_ne (Ne.symm ne)).mpr
    (List.mem_filter.mpr ⟨mq,by simp [hq]⟩)
  have le := List.length_pos_of_mem a2
  rw [List.length_erase_of_mem a1] at le
  change (keepRows A ps).length + rest.length = ps.length at e
  omega

/-- In a tight prefix, two distinct positive rows cannot share a live site. -/
theorem tight_disjoint {p q : Items n} (mp : p ∈ ps) (mq : q ∈ ps) (ne : p ≠ q)
    (wide : ∀ R ∈ ps, 2 ≤ (U ∩ R).card) (count : ps.length = a+1)
    (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card) (lower : row n (d-a))
    (sol : feasible U d h ps) (budget : 2*a+h+2 ≤ 3*d) :
    Disjoint (U ∩ p) (U ∩ q) := by
  refine disjoint_left.mpr ?_
  intro i ip iq
  obtain ⟨iu,im⟩ := mem_inter.mp ip
  have f := two_rows_survive (A := {i}) mp mq ne (by simpa using im)
    (by simpa using (mem_inter.mp iq).2)
  have g := escape_rows (a := a) (singleton_subset_iff.mpr iu)
    (ps := ps) (fun R m => wide R (List.mem_filter.mp m).1) ad room lower sol budget (by simp)
  rw [card_singleton] at g
  omega

/-- If the first paid test meets the free triple at x then, conditional
on a positive answer, the next question must avoid x and spend ≥3 sites. -/
theorem after_intersection {x : Fin n} {P : Items n}
    (size : U.card = 3*d+2) (xu : x ∈ U) (xb : x ∈ B) (xp : x ∈ P)
    (ad : 1 < d) (lower : row n (d-1)) (no : feasible (U \ Q) d h [P,B])
    (yes : feasible U d h [Q,P,B]) (budget : h+4 ≤ 3*d) :
    x ∉ Q ∧ 3 ≤ (U ∩ Q).card := by
  have off : x ∉ Q := by
    intro xq
    have := common_site (t := 2) xu
      (ps := [Q,P,B]) (by simp [xq,xp,xb]) ad (by omega) lower yes (by omega)
    omega
  refine ⟨off,?_⟩
  by_contra! small
  have := card_inter_add_card_sdiff U Q
  have := common_site (t := 2) (mem_sdiff.mpr ⟨xu,off⟩)
    (ps := [P,B]) (by simp [xp,xb]) ad (by omega) lower no (by omega)
  omega

end GroupCutoff.Strategy.Global
