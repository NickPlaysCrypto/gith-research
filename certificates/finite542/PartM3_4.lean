import PartM3_4Chunk0Proof
import PartM3_4Chunk1Proof
import PartM3_4Chunk2Proof
import PartM3_4Chunk3Proof
import PartM3_4Chunk4Proof
import PartM3_4Chunk5Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_4 {n : ℕ} {A : Finset ℕ}
    (hlo : 15626 ≤ n) (hhi : n ≤ 62500) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 81 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 20023
  · exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_4_0
  by_cases h1 : n < 25906
  · exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h1 hA hmin ancOk_M3_4_1
  by_cases h2 : n < 33634
  · exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h2 hA hmin ancOk_M3_4_2
  by_cases h3 : n < 43593
  · exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h3 hA hmin ancOk_M3_4_3
  by_cases h4 : n < 56616
  · exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h4 hA hmin ancOk_M3_4_4
  exact mod3_chain_sound (NMax := 62500) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_4 iUb_M3_4 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_4_5


end OMA.Finite542Modular
