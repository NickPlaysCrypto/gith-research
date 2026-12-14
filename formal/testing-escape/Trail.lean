import Merge
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d a h t : ℕ} {U Q : Items n} {x y z : Fin n} {ps : List (Items n)}

/-- Walk from site to site through live positive rows. A row occurrence
can be used only once. A simple path in the incidence graph has this form. -/
inductive RowTrail (U : Items n) : List (Items n) → Fin n → Fin n → Prop
  | here {ps : List (Items n)} {x : Fin n} (xu : x ∈ U) : RowTrail U ps x x
  | step {ps : List (Items n)} {p : Items n} {x y z : Fin n}
      (mp : p ∈ ps) (xp : x ∈ U ∩ p) (yp : y ∈ U ∩ p) (xy : x ≠ y)
      (rest : RowTrail U (ps.erase p) y z) : RowTrail U ps x z

theorem paint_trail (trail : RowTrail U ps x z) (wide : ∀ p ∈ ps, 2 ≤ (U ∩ p).card) :
    ∃ cs, fullColor U cs ∧ paints cs ps ∧ decCost cs ≤ ps.length ∧ sameColor cs x z := by
  induction trail with
  | here xu =>
    obtain ⟨cs,v,h,b⟩ := paint_all wide
    obtain ⟨D,m,i⟩ := v.2 _ xu
    exact ⟨cs,v,h,b,D,m,i,i⟩
  | @step ps p x y z mp xp yp xy _ ih =>
    obtain ⟨cs,v,h,b,link⟩ := ih (fun q m => wide q (List.mem_of_mem_erase m))
    obtain ⟨ds,w,g,k,l⟩ := paint_merge v h xp yp xy
    refine ⟨ds,w,?_,?_,l z link⟩
    · intro q m
      by_cases eq : q = p
      · exact g q (List.mem_cons.mpr (Or.inl eq))
      exact g q (List.mem_cons_of_mem _ ((List.mem_erase_of_ne eq).mpr m))
    · rw [List.length_erase_of_mem mp] at b
      have := List.length_pos_of_mem mp
      omega

theorem wide_bound (wide : ∀ p ∈ ps, 2 ≤ (U ∩ p).card)
    (cnt : ps.length ≤ a) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (sol : feasible U d h ps) : a+3*(d-a) ≤ h := by
  obtain ⟨cs,v,g,k⟩ := paint_all wide
  exact chromatic_bound v.1 g (k.trans cnt) ad room lower sol

theorem positive_trail (wide : ∀ p ∈ ps, 2 ≤ (U ∩ p).card)
    (cnt : ps.length ≤ a) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (yes : feasible U d h (Q::ps))
    (short : h < a+3*(d-a)) (xq : x ∈ Q) (zq : z ∈ Q)
    (trail : RowTrail U ps x z) : x = z := by
  by_contra ne
  obtain ⟨cs,v,g,k,D,m,xd,zd⟩ := paint_trail trail wide
  apply short.not_ge
  apply chromatic_bound v.1 _ (k.trans cnt) ad room lower yes
  intro p mp
  rcases List.mem_cons.mp mp with rfl|pold
  · exact ⟨D,m,one_lt_card.mpr ⟨x,mem_inter.mpr ⟨xd,xq⟩,z,mem_inter.mpr ⟨zd,zq⟩,ne⟩⟩
  exact g p pold

/-- Every candidate question must be rainbow on incidence components.
Its negative answer must overshoot the available space or leave a thin row. -/
theorem forced_split (wide : ∀ p ∈ ps, 2 ≤ (U ∩ p).card)
    (cnt : ps.length ≤ a) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (no : feasible (U \ Q) d h ps)
    (yes : feasible U d h (Q::ps)) (short : h < a+3*(d-a)) :
    (∀ x ∈ Q, ∀ z ∈ Q, RowTrail U ps x z → x = z) ∧
    ((U \ Q).card < 3*(d-a)+2+a ∨ ∃ p ∈ ps, ((U \ Q) ∩ p).card < 2) := by
  refine ⟨fun _ m _ k => positive_trail wide cnt ad room lower yes short m k,?_⟩
  by_contra! bad
  exact short.not_ge (wide_bound bad.2 cnt ad bad.1 lower no)

theorem three_survive (wide : ∀ p ∈ ps, 3 ≤ (U ∩ p).card)
    (rain : ∀ x ∈ Q, ∀ z ∈ Q, RowTrail U ps x z → x = z) :
    ∀ p ∈ ps, 2 ≤ ((U \ Q) ∩ p).card := by
  intro p mp
  have small : ((U ∩ p) ∩ Q).card ≤ 1 := by
    by_contra! gt
    obtain ⟨i,im,j,jm,ij⟩ := one_lt_card.mp gt
    obtain ⟨ip,iq⟩ := mem_inter.mp im
    obtain ⟨jp,jq⟩ := mem_inter.mp jm
    exact ij (rain i iq j jq (.step mp ip jp ij (.here (mem_inter.mp jp).1)))
  have eq : (U \ Q) ∩ p = (U ∩ p) \ Q := by
    ext i; simp [and_assoc,and_left_comm,and_comm]
  have := card_inter_add_card_sdiff (U ∩ p) Q
  have := wide p mp
  rw [eq]
  omega

theorem forced_size (wide : ∀ p ∈ ps, 3 ≤ (U ∩ p).card)
    (cnt : ps.length ≤ a) (ad : a < d) (room : 3*(d-a)+2+a ≤ U.card)
    (lower : row n (d-a)) (no : feasible (U \ Q) d h ps)
    (yes : feasible U d h (Q::ps)) (short : h < a+3*(d-a)) :
    U.card < (U ∩ Q).card + (3*(d-a)+2+a) := by
  obtain ⟨rain,size|thin⟩ := forced_split
    (fun p m => le_trans (by decide : 2 ≤ 3) (wide p m)) cnt ad room lower no yes short
  · have := card_inter_add_card_sdiff U Q
    omega
  · obtain ⟨p,m,bad⟩ := thin
    exact False.elim (bad.not_ge (three_survive wide rain p m))

end GroupCutoff.Strategy.Global
