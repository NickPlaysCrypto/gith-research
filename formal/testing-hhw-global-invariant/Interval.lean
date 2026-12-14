import Ledger
import Sibling
open Finset
namespace GroupCutoff.Strategy.Global
open GroupCutoff.Strategy.Exchange
variable {n d : ℕ} {A B C D U : Items n} {ps : List (Items n)}
  {keep : Items n → Bool} {Y : Finset (Items n)} {q : ℕ} {w : Items n → ℕ}

/-- The entire feasible open Johnson neighbourhood of the single class is
on the discarded side. This requires one common retained family. -/
theorem ball (near : NearestIn keep U B d ps A C)
    (loss : ∀ X ∈ singles U B d ps, keep X = false)
    {R X : Items n} (single : R ∈ singles U B d ps)
    (xf : X ∈ family U d (B :: ps))
    (close : (X \ R).card < (A \ C).card) :
    X ∈ other keep U B d ps := by
  refine mem_filter.mpr ⟨xf,?_⟩
  by_cases one : (X ∩ B).card = 1
  · exact loss X (mem_filter.mpr ⟨xf,one⟩)
  have pos : 0 < (X ∩ B).card := by
    have h := ((family_iff ..).mp xf).2.2 B (by simp)
    obtain ⟨i,ix,ib⟩ := not_disjoint_iff.mp h
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨ix,ib⟩⟩
  have many : 1 < (X ∩ B).card := by omega
  obtain ⟨rf,rs⟩ := mem_filter.mp single
  cases e : keep X with
  | false => rfl
  | true => exact False.elim ((not_le.mpr close) (near.2.2.2.2.2 X xf many e R rf rs))

/-- A tag alone suffices to pay for entering a ball. The centre may depend
on the tag. We sum over distinct tags only, even where many balls overlap. -/
def inside (U B : Items n) (d : ℕ) (ps : List (Items n)) (k : ℕ) (y : Items n) :=
  ∃ R ∈ singles U B d ps, d < k + (y ∩ R).card

theorem transport (near : NearestIn keep U B d ps A C)
    (loss : ∀ X ∈ singles U B d ps, keep X = false)
    (localWeight : Robust (family U d (B :: ps)) D Y q w)
    (deep : ∀ y ∈ Y, inside U B d ps (A \ C).card y) :
    Robust (other keep U B d ps) D Y q w := by
  intro y hy T td tq
  obtain ⟨R,single,bound⟩ := deep y hy
  apply (localWeight y hy T td tq).trans
  apply card_le_card
  intro X m
  obtain ⟨xf,tag,miss,sub⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ball near loss single xf ?_,tag,miss,sub⟩
  have yx : y ⊆ X := tag ▸ sdiff_subset
  have le : (y ∩ R).card ≤ (X ∩ R).card :=
    card_le_card (inter_subset_inter yx (Subset.refl _))
  have sz := card_sdiff_add_card_inter X R
  have xd := ((family_iff ..).mp xf).2.1
  omega

theorem ball_cert (K : Type) [Field K] (near : NearestIn keep U B d ps A C)
    (loss : ∀ X ∈ singles U B d ps, keep X = false) (du : D ⊆ U)
    (ok : ∀ y ∈ Y, eligible D U d (B :: ps) y)
    (deep : ∀ y ∈ Y, inside U B d ps (A \ C).card y) (q : ℕ) :
    Cert (other keep U B d ps)
      (2^q * ∑ y ∈ Y, load D d q (price K D (B :: ps)) y) :=
  .fibre (transport near loss (rank_robust K du ok q) deep)

end GroupCutoff.Strategy.Global
