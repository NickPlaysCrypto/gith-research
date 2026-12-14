import Product
open Finset
namespace GroupCutoff.Strategy.Global
variable {m n q : ℕ} {F Y : Finset (Items n)} {D : Items n}

def supports (L : Finset (Items m)) (q c : ℕ) :=
  ∀ T ∈ (univ : Items m).powerset, T.card ≤ q →
    c ≤ (L.filter fun Z => T ⊆ Z ∧ Z ≠ univ).card

def tight (L : Finset (Items m)) (q c : ℕ) :=
  supports L q c ∧ ¬ supports L q (c+1)

def atSize (P : Finset (Items m)) (j : ℕ) :=
  ((univ : Items m).powersetCard j).filter fun Z => ∀ p ∈ P, ¬ Disjoint Z p

def triRows : Finset (Items 3) := {{0,1},{1,2},{2,0}}
def squareRows : Finset (Items 4) := {{0,1},{1,2},{2,3},{3,0}}
def adjacent (P : Finset (Items 4)) :=
  ∃ p ∈ P, ∃ v ∈ P, p ≠ v ∧ ¬ Disjoint p v
instance (P : Finset (Items 4)) : Decidable (adjacent P) := by unfold adjacent; infer_instance
def squareValue (P : Finset (Items 4)) (j : ℕ) :=
  if j = 1 then (if P = ∅ then 1 else 0) else
  if j = 2 then (if P = ∅ then 3 else if adjacent P then 1 else 2) else
  if j = 3 then 3 else 0

instance (L : Finset (Items m)) (k c : ℕ) : Decidable (supports L k c) := by
  unfold supports; infer_instance
instance (L : Finset (Items m)) (k c : ℕ) : Decidable (tight L k c) := by
  unfold tight; infer_instance

set_option maxRecDepth 30000
set_option maxHeartbeats 0
/-- Transport any small local support table, including the two above, to a
labelled core. Distinct retained patterns must lift to distinct inputs. -/
theorem lift_table (L : Items n → Finset (Items m)) (w : Items n → ℕ)
    (table : ∀ y ∈ Y, supports (L y) q (w y))
    (encode : Items n → Items m → Items n) (project : Items n → Items m)
    (inj : ∀ y ∈ Y, Function.Injective (encode y))
    (small : ∀ T ⊆ D, (project T).card ≤ T.card)
    (valid : ∀ y ∈ Y, ∀ T ⊆ D, ∀ Z ∈ L y, project T ⊆ Z → Z ≠ univ →
      encode y Z ∈ pool F D y T) : Robust F D Y q w := by
  intro y hy T td tq
  apply (table y hy (project T) (mem_powerset.mpr (subset_univ _)) ((small T td).trans tq)).trans
  apply card_le_card_of_injOn (encode y)
  · intro Z hz
    obtain ⟨a,b,c⟩ := mem_filter.mp hz
    exact valid y hy T td Z a b c
  · exact (inj y hy).injOn
end GroupCutoff.Strategy.Global
