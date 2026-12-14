import PartM3_2Chunk0Proof
import PartM3_2Chunk1Proof
import PartM3_2Chunk2Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_2 {n : ℕ} {A : Finset ℕ}
    (hlo : 2501 ≤ n) (hhi : n ≤ 6400) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 29 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 3493
  · exact mod3_chain_sound (NMax := 6400) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_2 iUb_M3_2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_2_0
  by_cases h1 : n < 4878
  · exact mod3_chain_sound (NMax := 6400) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_2 iUb_M3_2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h1 hA hmin ancOk_M3_2_1
  exact mod3_chain_sound (NMax := 6400) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_2 iUb_M3_2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_2_2


end OMA.Finite542Modular
