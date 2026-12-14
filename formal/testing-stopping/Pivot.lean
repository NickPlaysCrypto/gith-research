import Stopping

open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {F : Items n → Prop} {x : Fin n} {D : Items n}

/-- A single direction of exchange is enough. If the whole block is
marked, x may instead move to an available site from a second input. -/
structure Flexible (F : Items n → Prop) (D : Items n) (x : Fin n) : Prop where
  member : x ∈ D
  swap : ∀ A, F A → x ∈ A → ∀ y ∈ D, F (permute (Sw x y) A)
  move : ∀ A B, F A → F B → D ⊆ A → ∀ z ∈ B, z ∉ A → F (insert z (A.erase x))

theorem pivot_narrow (fl : Flexible F D x) (Q : Items n) (off : Disjoint D Q) (b : Prop) :
    Flexible (fun A => F A ∧ (Disjoint A Q ↔ b)) D x := by
  have hx : x ∉ Q := disjoint_left.mp off fl.member
  refine ⟨fl.member,?_,?_⟩
  · rintro A ⟨ha,u⟩ ax y yd
    exact ⟨fl.swap A ha ax y yd, (avoids x y Q A hx (disjoint_left.mp off yd)).trans u⟩
  · rintro A B ⟨ha,u⟩ ⟨hb,v⟩ da z bz az
    refine ⟨fl.move A B ha hb da z bz az,?_⟩
    rw [disjoint_insert_left]
    constructor
    · intro h
      apply u.mp
      exact disjoint_left.mpr fun i ia iq =>
        disjoint_left.mp h.2 (mem_erase.mpr ⟨by rintro rfl; contradiction,ia⟩) iq
    · intro h
      exact ⟨disjoint_left.mp (v.mpr h) bz, Disjoint.mono_left (erase_subset ..) (u.mpr h)⟩

theorem pivot_save (s : Strategy n) (F : Items n → Prop) (fl : Flexible F D x)
    (ok : ∀ A, F A → s.result A = A) :
    ∃ t : Strategy n, t.height ≤ s.height - 1 ∧ ∀ A, F A → x ∈ A → t.result A = A := by
  induction s generalizing F with
  | leaf a => exact ⟨leaf a,Nat.le_refl _,fun A ha _ => ok _ ha⟩
  | test Q l r il ir =>
    simp only [height, Nat.add_sub_cancel]
    by_cases touch : ¬ Disjoint D Q
    · obtain ⟨y,yd,yq⟩ := not_disjoint_iff.mp touch
      refine ⟨rename (Sw x y) r, by rw [rename_height]; exact le_max_right ..,?_⟩
      intro A ha ax
      have ay : y ∈ permute (Sw x y) A := (swap_mem ..).mpr (by simpa using ax)
      have hit : ¬ Disjoint (permute (Sw x y) A) Q := not_disjoint_iff.mpr ⟨y,ay,yq⟩
      have e := ok _ (fl.swap A ha ax y yd)
      rw [result,if_neg hit] at e
      rw [rename_spec,e,permute_back]
    have off := not_not.mp touch
    by_cases z : max l.height r.height = 0
    · have agree (A B : Items n) (ha : F A) (hb : F B)
          (same : Disjoint A Q ↔ Disjoint B Q) : A = B := by
        have a := ok A ha
        have b := ok B hb
        simp only [result,same] at a
        rw [result] at b
        by_cases miss : Disjoint B Q
        · rw [if_pos miss] at a b
          exact a.symm.trans ((constant_zero l (by omega) _ _).trans b)
        · rw [if_neg miss] at a b
          exact a.symm.trans ((constant_zero r (by omega) _ _).trans b)
      have full (A : Items n) (ha : F A) (ax : x ∈ A) : D ⊆ A := by
        intro y yd
        have e := agree _ _ (fl.swap A ha ax y yd) ha
          (avoids x y Q A (disjoint_left.mp off fl.member) (disjoint_left.mp off yd))
        have h := swap_mem x y A y
        rw [e,Equiv.swap_apply_right] at h; exact h.mpr ax
      have sub (A B : Items n) (ha : F A) (hb : F B) (ax : x ∈ A) (bx : x ∈ B) :
          B ⊆ A := by
        intro i ib
        by_contra ia
        let C := insert i (A.erase x)
        have hc : F C := fl.move A B ha hb (full A ha ax) i ib ia
        have xc : x ∉ C := by
          have ne : x ≠ i := by rintro rfl; contradiction
          simp [C,ne]
        have neq : ¬ (Disjoint A Q ↔ Disjoint B Q) :=
          fun h => ia ((agree _ _ ha hb h).symm ▸ ib)
        have ac : ¬ (Disjoint A Q ↔ Disjoint C Q) :=
          fun h => xc ((agree _ _ ha hc h) ▸ ax)
        have bc : ¬ (Disjoint B Q ↔ Disjoint C Q) :=
          fun h => xc ((agree _ _ hb hc h) ▸ bx)
        tauto
      obtain ⟨t,ht,good⟩ := leaf_solution (fun A => F A ∧ x ∈ A)
        (fun A B a b => Subset.antisymm (sub B A b.1 a.1 b.2 a.2) (sub A B a.1 b.1 a.2 b.2))
      exact ⟨t,ht.le.trans (Nat.zero_le _),fun A ha ax => good A ⟨ha,ax⟩⟩
    obtain ⟨u,hu,lu⟩ := il _ (pivot_narrow fl Q off True) (by
      rintro A ⟨ha,hb⟩
      simpa only [result,if_pos (hb.mpr trivial)] using ok A ha)
    obtain ⟨v,hv,rv⟩ := ir _ (pivot_narrow fl Q off False) (by
      rintro A ⟨ha,hb⟩
      simpa only [result,if_neg hb.mp] using ok A ha)
    refine ⟨test Q u v,by simp only [height]; omega,?_⟩
    intro A ha ax
    rw [result]
    split
    · exact lu A ⟨ha,iff_true_intro (by assumption)⟩ ax
    · exact rv A ⟨ha,iff_false_intro (by assumption)⟩ ax

end GroupCutoff.Strategy.Global
