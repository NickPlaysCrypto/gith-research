import Islands
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h : ℕ} {U B : Items n}

theorem read_sites (V : Items n) (F : Items n → Prop)
    (det : ∀ X Y, F X → F Y → (∀ i ∈ V, i ∈ X ↔ i ∈ Y) → X = Y) :
    ∃ s : Strategy n, s.height ≤ V.card ∧ ∀ X, F X → s.result X = X := by
  induction V using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨s,a,b⟩ := leaf_solution F (fun X Y fx fy => det X Y fx fy (by simp))
    exact ⟨s,by simpa using a,b⟩
  | @insert x V fresh ih =>
    have part (b : Prop) : ∃ s : Strategy n, s.height ≤ V.card ∧
        ∀ X, (F X ∧ (x ∈ X ↔ b)) → s.result X = X := by
      apply ih
      rintro X Y ⟨fx,mx⟩ ⟨fy,my⟩ eq
      apply det X Y fx fy
      intro i mi
      rcases mem_insert.mp mi with rfl|m
      · exact mx.trans my.symm
      exact eq i m
    obtain ⟨l,lo,no⟩ := part False
    obtain ⟨r,ro,yes⟩ := part True
    refine ⟨test {x} l r,?_,?_⟩
    · rw [height,card_insert_of_notMem fresh]; omega
    intro X fx
    by_cases hx : x ∈ X
    · simpa [result,hx] using yes X ⟨fx,by simp [hx]⟩
    simpa [result,hx] using no X ⟨fx,by simp [hx]⟩

theorem read_except_one (U : Items n) (d : ℕ) (pos : 0 < U.card) :
    feasible U d (U.card-1) [] := by
  obtain ⟨x,xu⟩ := card_pos.mp pos
  rw [← card_erase_of_mem xu]
  apply read_sites (U.erase x) (fun X => X ∈ family U d [])
  intro X Y mx my eq
  obtain ⟨vx,ex,_⟩ := (family_iff ..).mp mx
  obtain ⟨vy,ey,_⟩ := (family_iff ..).mp my
  have sub (off : x ∉ X) : X ⊆ Y :=
    fun i ix => (eq i (mem_erase.mpr ⟨by rintro rfl; contradiction,vx ix⟩)).mp ix
  by_cases hx : x ∈ X
  · apply Eq.symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro i iy
    by_cases ie : i = x
    · rwa [ie]
    exact (eq i (mem_erase.mpr ⟨ie,vy iy⟩)).mpr iy
  exact eq_of_subset_of_card_le (sub hx) (by omega)

/-- An unrestricted lower row also controls the positive child of a triple.
The negative child can be solved by individual tests within the spare budget. -/
theorem restart (bd : B ⊆ U) (big : 3 ≤ B.card) (room : 3*d+2 ≤ U.card)
    (pos : 0 < d) (lower : row n d) (sol : feasible U d h [B]) :
    3*d-1 ≤ h := by
  obtain ⟨D,db,sz⟩ := exists_subset_card_eq big
  obtain ⟨V,dv,vu,vc⟩ := exists_subsuperset_card_eq (db.trans bd)
    (show D.card ≤ 3*d+2 by omega) room
  have cnt := card_sdiff_add_card_eq_card dv
  obtain ⟨l,lo,no⟩ := read_except_one (V \ D) d (by omega)
  obtain ⟨r,ro,yes⟩ := sol
  have ok : feasible V d ((max ((V \ D).card - 1) h)+1) [] := by
    refine ⟨test D l r,by rw [height];omega,?_⟩
    intro X m
    obtain ⟨xv,e,_⟩ := (family_iff ..).mp m
    rw [result]
    split
    · rename_i miss
      exact no X (mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨xv,miss⟩,e⟩)
    · rename_i hit
      apply yes
      refine (family_iff ..).mpr ⟨xv.trans vu,e,?_⟩
      intro p mp
      have : p = B := by simpa using mp
      subst p
      exact fun miss => hit (Disjoint.mono_right db miss)
  have := lower V vc _ ok
  omega

end GroupCutoff.Strategy.Global
