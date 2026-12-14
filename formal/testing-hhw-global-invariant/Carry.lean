import Product
open Finset
namespace GroupCutoff.Strategy.Global
def pair8 : Items 8 := {6,7}
def outside8 := family ((univ : Items 8) \ pair8) 3 [{0,1}]
def fibre8 := (outside8.image (insert 6)) ∪ (outside8.image (insert 7))

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem carry_count : outside8.card = 16 ∧ fibre8.card = 32 := by decide +kernel

theorem carry_tag : Cert outside8 18 := by
  refine .query (by rw [carry_count.1]; decide)
    (fun Q => (outside8.filter fun y => Disjoint y Q).card)
    (fun Q => (outside8.filter fun y => ¬ Disjoint y Q).card)
    (fun _ => .count _) (fun _ => .count _) ?_
  have test : ∀ Q ∈ (univ : Items 8).powerset, 18 ≤ 2 * max
      (outside8.filter fun y => Disjoint y Q).card
      (outside8.filter fun y => ¬ Disjoint y Q).card := by decide +kernel
  exact fun Q => test Q (mem_powerset.mpr (subset_univ _))

theorem carry_common : Common fibre8 pair8 outside8 1 := by
  have w : ∀ T ∈ pair8.powerset, T.card ≤ 1 →
      ∃ Z ∈ pair8.powerset, ¬ pair8 ⊆ Z ∧ T ⊆ Z ∧ ∀ y ∈ outside8, Z ∪ y ∈ fibre8 := by
    decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro T sub le
  obtain ⟨Z,zd,z⟩ := w T (mem_powerset.mpr sub) le
  exact ⟨Z,mem_powerset.mp zd,z⟩

theorem carry_depth (s : Strategy 8) (ok : solves s fibre8) : 5 < s.height := by
  have ny : outside8.Nonempty := card_pos.mp (by rw [carry_count.1]; decide)
  have hard := product_bound s ok ny carry_common carry_tag
  by_contra! le
  have aux := hard.trans (Nat.pow_le_pow_right (by decide) le)
  exact (show ¬ (2:ℕ)^1 * 18 ≤ 2^5 by decide) aux
end GroupCutoff.Strategy.Global
