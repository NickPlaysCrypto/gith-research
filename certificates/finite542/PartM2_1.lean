import Core5

open Finset
namespace OMA.Finite542Modular
def wP_M2_1_0 : ℕ := 0x10a70429c10a70429c10a702e180b8602f140b860269009a40166c059b00000000002e480b9202b4c0ad30873421cd0873421cd030680c1a0264c099309e7c279f000000000073541cd5000000000002f800be002f800000cb0032c00000000001046c0a1b0286c0a1b00000000061a8186a0
def wP_M2_1_1 : ℕ := 0x53500000000000f0c00000000000000000000000000000000000000000000000000e9780000000000a1b00000000061a830d40
def wP_M2_1_2 : ℕ := 0xfc0000000000000000000000000000000000000000000000000020d4000000000000000000000000000000001f14075300000000002e2000000000000000000000000000000000470011c00000000000fbac07eb00000000015114567f61a822b9f
def wP_M2_1_3 : ℕ := 0xe0b8000000000000000000045f66b5b0d40
def wFn_M2_1 (di : ℕ) : ℕ := match di with | 0 => wP_M2_1_0 | 1 => wP_M2_1_1 | 2 => wP_M2_1_2 | 3 => wP_M2_1_3 | _ => 0
def cert_M2_1 : PCert := ⟨4, 55, 55, 99999, 99999000000000, wFn_M2_1⟩
theorem cov_M2_1_raw : directCovOk cert_M2_1 = true := by decide +kernel
theorem cov_M2_1 : CovProp cert_M2_1 := covProp_of_direct (Or.inl rfl) (by decide) (by decide) cov_M2_1_raw
theorem mod2Ok_M2_1 : mod2SymOk cert_M2_1 2 28 5501 24 = true := by decide +kernel
theorem bound_M2_1 : ∀ (n : ℕ) (A : Finset ℕ), 5501 ≤ n → Erdos542.IsLcmFree n A →
    (∃ a ∈ A, 2 ≤ a ∧ a ≤ 28) → ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ 1 :=
  mod2_symbolic_sound (Or.inl rfl) (by decide) (by decide) cov_M2_1 (by omega) (by decide) mod2Ok_M2_1


end OMA.Finite542Modular
