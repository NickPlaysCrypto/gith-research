import Retain

open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h : ℕ} {U D P : Items n} {ps : List (Items n)} {x y : Fin n}

/-- Remove only the rows discharged by the selected marks. -/
def keepRows (P : Items n) (ps : List (Items n)) :=
  ps.filter fun p => decide (Disjoint P p)

/-- Rows avoiding P may still use the reserve. Every other row survives
one missing member of the enlarged block. -/
def covered (P : Items n) (y : Fin n) (ps : List (Items n)) :=
  ∀ p ∈ ps, Disjoint P p ∨ 2 ≤ (insert y P ∩ p).card

theorem retained (pu : P ⊆ U) (yu : y ∈ U) (ny : y ∉ P) (hd : P.card ≤ d)
    (cov : covered P y ps) (can : feasible U d h ps) :
    feasible (U \ P) (d-P.card) (h-P.card) (keepRows P ps) := by
  obtain ⟨s,lo,ok⟩ := can
  have small : (insert y P).card ≤ P.card + 1 := (card_insert_of_notMem ny).le
  have safe : ∀ p ∈ keepRows P ps, Disjoint P p :=
    fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have solve : ∀ A, guarded U (insert y P) d 1 (keepRows P ps) A → s.result A = A := by
    rintro A ⟨m,w⟩
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp m
    apply ok A
    refine (family_iff ..).mpr ⟨au,ac,?_⟩
    intro p hp blank
    rcases cov p hp with off|many
    · exact hits p (List.mem_filter.mpr ⟨hp,decide_eq_true off⟩) blank
    · have sub : insert y P ∩ p ⊆ insert y P \ A := by
        intro i hi
        obtain ⟨id,ip⟩ := mem_inter.mp hi
        exact mem_sdiff.mpr ⟨id,fun ia => disjoint_left.mp blank ia ip⟩
      have := card_le_card sub
      omega
  obtain ⟨r,sz,valid⟩ := guard_many P (insert_subset yu pu) (subset_insert ..)
    (by decide) small hd safe s solve
  exact ⟨r,by omega,valid⟩

theorem stop_retain (du : D ⊆ U) (yd : y ∈ D) (hd : D.card - 1 ≤ d)
    (st : stopping D ps) (can : feasible U d h ps) :
    feasible (U \ D.erase y) (d-(D.card-1)) (h-(D.card-1)) (keepRows D ps) := by
  have cov : covered (D.erase y) y ps := by
    intro p hp
    rw [insert_erase yd]
    exact (st p hp).imp (Disjoint.mono_left (erase_subset ..)) id
  have rows : keepRows (D.erase y) ps = keepRows D ps := by
    apply List.filter_congr
    intro p hp
    by_cases blank : Disjoint D p
    · simp [blank,Disjoint.mono_left (erase_subset y D) blank]
    have meet : ¬ Disjoint (D.erase y) p := by
      intro none
      have sub : D ∩ p ⊆ {y} := by
        intro i m
        obtain ⟨a,b⟩ := mem_inter.mp m
        apply mem_singleton.mpr
        by_contra neq
        exact disjoint_left.mp none (mem_erase.mpr ⟨neq,a⟩) b
      have := card_le_card sub
      rw [card_singleton] at this
      have := (st p hp).resolve_left blank
      omega
    simp [blank,meet]
  have z := retained ((erase_subset ..).trans du) (du yd) (notMem_erase y D)
    (by rw [card_erase_of_mem yd]; exact hd) cov can
  rwa [rows,card_erase_of_mem yd] at z

theorem dominates (xu : x ∈ U) (yu : y ∈ U) (ne : y ≠ x) (hd : 0 < d)
    (more : ∀ p ∈ ps, x ∈ p → y ∈ p) (can : feasible U d h ps) :
    feasible (U \ {x}) (d-1) (h-1) (keepRows {x} ps) := by
  have cov : covered {x} y ps := by
    intro p hp
    by_cases xp : x ∈ p
    · right
      have sub : ({y,x} : Items n) ⊆ insert y {x} ∩ p :=
        subset_inter (Subset.refl _) (insert_subset (more p hp xp) (singleton_subset_iff.mpr xp))
      exact le_trans (by simp [ne]) (card_le_card sub)
    · left; simpa
  simpa using retained (singleton_subset_iff.mpr xu) yu (by simpa using ne)
    (by rw [card_singleton]; omega) cov can

end GroupCutoff.Strategy.Global
