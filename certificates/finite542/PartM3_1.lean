import PartM3_1Chunk0Proof
import PartM3_1Chunk1Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_1 {n : ℕ} {A : Finset ℕ}
    (hlo : 1008 ≤ n) (hhi : n ≤ 2500) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 29 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 1657
  · exact mod3_chain_sound (NMax := 2500) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_1 iUb_M3_1 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_1_0
  exact mod3_chain_sound (NMax := 2500) (Or.inr (Or.inl rfl)) (by decide) (by decide) cov_M3_1 iUb_M3_1 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_1_1


end OMA.Finite542Modular
