import PartM2_0Chunk0Proof
import PartM2_0Chunk1Proof
import PartM2_0Chunk2Proof
import PartM2_0Chunk3Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M2_0 {n : ℕ} {A : Finset ℕ}
    (hlo : 1008 ≤ n) (hhi : n ≤ 5500) (hA : Erdos542.IsLcmFree n A) (hex : ∃ a ∈ A, 2 ≤ a ∧ a ≤ 28) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ 1 := by
  by_cases h0 : n < 1578
  · exact mod2_conc_chain_sound (Or.inl rfl) (by decide) (by decide) cov_M2_0 iUb_M2_0 (by omega) (by omega) h0 (by decide) (by omega) (by decide) hA hex subLbs_M2_0_ok ancOk_M2_0_0
  by_cases h1 : n < 2470
  · exact mod2_conc_chain_sound (Or.inl rfl) (by decide) (by decide) cov_M2_0 iUb_M2_0 (by omega) (by omega) h1 (by decide) (by omega) (by decide) hA hex subLbs_M2_0_ok ancOk_M2_0_1
  by_cases h2 : n < 3868
  · exact mod2_conc_chain_sound (Or.inl rfl) (by decide) (by decide) cov_M2_0 iUb_M2_0 (by omega) (by omega) h2 (by decide) (by omega) (by decide) hA hex subLbs_M2_0_ok ancOk_M2_0_2
  exact mod2_conc_chain_sound (Or.inl rfl) (by decide) (by decide) cov_M2_0 iUb_M2_0 (by omega) (by omega) (by omega) (by decide) (by omega) (by decide) hA hex subLbs_M2_0_ok ancOk_M2_0_3


end OMA.Finite542Modular
