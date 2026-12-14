import PartM3_5Chunk0Proof
import PartM3_5Chunk1Proof

open Finset
namespace OMA.Finite542Modular
theorem bound_M3_5 {n : ℕ} {A : Finset ℕ}
    (hlo : 62501 ≤ n) (hhi : n ≤ 100000) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, 126 ≤ a) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := by
  by_cases h0 : n < 80011
  · exact mod3_chain_sound (NMax := 100000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_5 iUb_M3_5 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) h0 hA hmin ancOk_M3_5_0
  exact mod3_chain_sound (NMax := 100000) (Or.inr (Or.inr rfl)) (by decide) (by decide) cov_M3_5 iUb_M3_5 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hA hmin ancOk_M3_5_1


end OMA.Finite542Modular
