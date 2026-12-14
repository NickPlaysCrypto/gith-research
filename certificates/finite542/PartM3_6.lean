import PartM3_6Chunk0Proof
import PartM3_6Chunk1Proof
import PartM3_6Chunk2Proof
import PartM3_6Chunk3Proof
import PartM3_6Chunk4Proof
import PartM3_6Chunk5Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_6 {n : ℕ} {A : Finset ℕ}
    (hlo : 100001 ≤ n) (hhi : n ≤ 250000) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 201 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 117021
  · exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_6_0
  by_cases h1 : n < 136966
  · exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h1 hA hmin ancOk_M3_6_1
  by_cases h2 : n < 160324
  · exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h2 hA hmin ancOk_M3_6_2
  by_cases h3 : n < 187735
  · exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h3 hA hmin ancOk_M3_6_3
  by_cases h4 : n < 219850
  · exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h4 hA hmin ancOk_M3_6_4
  exact mod3_chain_sound (NMax := 250000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_6 iUb_M3_6 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_6_5



end OMA.Finite542Modular
