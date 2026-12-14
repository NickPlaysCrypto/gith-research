import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Reserve two simultaneous uses of a bridge, as in arXiv 1805.00840. -/

namespace H1Methods.Reserve

open Finset Equiv

variable {ι : Type*} [DecidableEq ι]

/-- Align two distinct slots by a permutation, even if the pairs overlap. -/
theorem align {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Perm ι, p a = c ∧ p b = d := by
  have hc : c ≠ swap a c b := by
    intro h
    exact hab ((swap a c).injective ((swap_apply_left a c).trans h))
  refine ⟨(swap a c).trans (swap (swap a c b) d), ?_, ?_⟩
  · simp only [trans_apply, swap_apply_left, swap_apply_of_ne_of_ne hc hcd]
  · exact swap_apply_left _ _

/-- Spend two slots at both ends, preserving two per future attachment.
The same relabeling works for any sizes of the component matchings. -/
theorem bridge [Fintype ι] (L R : Finset ι) (t u : ℕ)
    (hl : 2 * (t+1) ≤ L.card) (hr : 2 * (u+1) ≤ R.card) :
    ∃ (p : Perm ι) (S : Finset ι), S.card = 2 ∧ S ⊆ L ∧ S.image p ⊆ R ∧
      2 * t ≤ (L \ S).card ∧ 2 * u ≤ (R \ S.image p).card ∧
      ∀ f g : ι → ℕ, (∑ i, (f i + g (p i) + if i ∈ S then 1 else 0)) =
        (∑ i, f i) + (∑ i, g i) + 2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < L.card by omega)
  obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨p,hac,hbd⟩ := align hab hcd
  let S : Finset ι := {a,b}
  have hs : S.card = 2 := by simp [S, hab]
  have hi : S.image p = {c,d} := by simp [S, hac, hbd]
  have hl' : S ⊆ L := by simp [S, Finset.insert_subset_iff, ha, hb]
  have hr' : S.image p ⊆ R := by simp [hi, Finset.insert_subset_iff, hc, hd]
  refine ⟨p, S, hs, hl', hr', ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hl', hs]
    omega
  · rw [card_sdiff_of_subset hr', card_image_of_injective _ p.injective, hs]
    omega
  · intro f g
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p g, sum_boole]
    simp [hs]

end H1Methods.Reserve
