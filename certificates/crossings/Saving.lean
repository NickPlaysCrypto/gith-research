import Disclosure
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

theorem constant_zero (s : Strategy n) (h : s.height ≤ 0) (A B : Items n) :
    s.result A = s.result B := by
  cases s with
  | leaf => rfl
  | test => simp [height] at h

theorem leaf_solution (F : Items n → Prop) (uniq : ∀ A B, F A → F B → A = B) :
    ∃ t : Strategy n, t.height = 0 ∧ ∀ A, F A → t.result A = A := by
  by_cases h : ∃ A, F A
  · obtain ⟨A,ha⟩ := h
    exact ⟨leaf A,rfl,fun B hb => uniq A B ha hb⟩
  · exact ⟨leaf ∅,rfl,fun A ha => False.elim (h ⟨A,ha⟩)⟩

theorem save (s : Strategy n) (F : Items n → Prop) (x y : Fin n)
    (xy : x ≠ y) (tw : Twins F x y) (ok : ∀ A, F A → s.result A = A) :
    ∃ t : Strategy n, t.height ≤ s.height - 1 ∧ ∀ A, F A → x ∈ A → t.result A = A := by
  induction s generalizing F with
  | leaf a => exact ⟨leaf a,Nat.le_refl _,fun A ha _ => ok A ha⟩
  | test q l r ihl ihr =>
    simp only [height, Nat.add_sub_cancel]
    by_cases hx : x ∈ q
    · refine ⟨r,le_max_right ..,?_⟩
      intro A ha ax
      have p : ¬ Disjoint A q := fun h => disjoint_left.mp h ax hx
      simpa only [result, if_neg p] using ok A ha
    by_cases hy : y ∈ q
    · refine ⟨rename (Sw x y) r, by rw [rename_height]; exact le_max_right ..,?_⟩
      intro A ha ax
      have ay : y ∈ permute (Sw x y) A := (swap_mem ..).mpr (by simpa using ax)
      have p : ¬ Disjoint (permute (Sw x y) A) q := fun h => disjoint_left.mp h ay hy
      have eq := ok _ (tw.exchange A ha)
      rw [result,if_neg p] at eq
      rw [rename_spec, eq, permute_back]
    by_cases z : max l.height r.height = 0
    · have fixed (A : Items n) (ha : F A) : permute (Sw x y) A = A := by
        have h := ok _ (tw.exchange A ha)
        have k := ok _ ha
        simp only [result, avoids x y q A hx hy] at h
        rw [result] at k
        by_cases aq : Disjoint A q
        · rw [if_pos aq] at h k
          exact h.symm.trans ((constant_zero l (by omega) _ _).trans k)
        · rw [if_neg aq] at h k
          exact h.symm.trans ((constant_zero r (by omega) _ _).trans k)
      have same (A : Items n) (ha : F A) : x ∈ A ↔ y ∈ A := by
        have e := swap_mem x y A x
        rw [fixed A ha, Equiv.swap_apply_left] at e
        exact e
      have sub (A B : Items n) (ha : F A) (hb : F B) (ax : x ∈ A) : B ⊆ A := by
        intro i bi
        by_contra ai
        have ay := (same _ ha).mp ax
        have h := tw.move A B ha hb ax ay i bi ai
        have yy : y ∈ insert i (A.erase x) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm xy,ay⟩)
        have xx := (same _ h).mpr yy
        have xi : x ≠ i := by rintro rfl; contradiction
        simp [xi] at xx
      obtain ⟨t,ht,good⟩ := leaf_solution (fun A => F A ∧ x ∈ A)
        (fun A B a b => Subset.antisymm (sub B A b.1 a.1 b.2) (sub A B a.1 b.1 a.2))
      exact ⟨t,ht.le.trans (Nat.zero_le _),fun A ha ax => good A ⟨ha,ax⟩⟩
    obtain ⟨u,hu,lu⟩ := ihl _ (narrow tw q hx hy True) (by
      rintro A ⟨ha,hb⟩
      simpa only [result,if_pos (hb.mpr trivial)] using ok A ha)
    obtain ⟨v,hv,rv⟩ := ihr _ (narrow tw q hx hy False) (by
      rintro A ⟨ha,hb⟩
      simpa only [result,if_neg hb.mp] using ok A ha)
    refine ⟨test q u v,by simp only [height]; omega,?_⟩
    intro A ha ax
    rw [result]
    split
    · exact lu A ⟨ha,iff_true_intro (by assumption)⟩ ax
    · exact rv A ⟨ha,iff_false_intro (by assumption)⟩ ax
end GroupCutoff.Strategy
