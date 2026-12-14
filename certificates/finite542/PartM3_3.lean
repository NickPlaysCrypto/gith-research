import PartM3_3Chunk0Proof
import PartM3_3Chunk1Proof
import PartM3_3Chunk2Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_3 {n : ℕ} {A : Finset ℕ}
    (hlo : 6401 ≤ n) (hhi : n ≤ 15625) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 29 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 8628
  · exact mod3_chain_sound (NMax := 15625) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_3 iUb_M3_3 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_3_0
  by_cases h1 : n < 11666
  · exact mod3_chain_sound (NMax := 15625) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_3 iUb_M3_3 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h1 hA hmin ancOk_M3_3_1
  exact mod3_chain_sound (NMax := 15625) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_3 iUb_M3_3 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_3_2


end OMA.Finite542Modular
