import Core5

open Finset
namespace OMA.Finite542Modular
def wP_M2_0_0 : ℕ := 0x88e033c00cf0038f40e3d0090c024302b0406050134804d200c74031d0000000000175c05d7015a405690439c10e70439c10e701834060d0165c059705274149d000000000039a80e6a000000000038cc0e33038cc000006bec1afb00000000008234038000e00038000000000030d40c350
def wP_M2_0_1 : ℕ := 0x9980000000000000000000000000000000000000000000000000078e000000000001d800000000030d4186a0
def wP_M2_0_2 : ℕ := 0xc9400000000000000000000000000000000309803a0000000000017100000000000000000000000000000000022e008b8000000000074380000000000000002942b3f30d411a79
def wP_M2_0_3 : ℕ := 0x6ae400000000000000000006ff3293d86a0
def wFn_M2_0 (di : ℕ) : ℕ := match di with | 0 => wP_M2_0_0 | 1 => wP_M2_0_1 | 2 => wP_M2_0_2 | 3 => wP_M2_0_3 | _ => 0
def cert_M2_0 : PCert := ⟨4, 55, 55, 49999, 49999000000000, wFn_M2_0⟩
theorem cov_M2_0_raw : directCovOk cert_M2_0 = true := by decide +kernel
theorem cov_M2_0 : CovProp cert_M2_0 := covProp_of_direct (Or.inl rfl) (by decide) (by decide) cov_M2_0_raw
theorem iUb_M2_0 : iAvgUBNat cert_M2_0 = 295928094701007171 := by decide +kernel
def subLbs_M2_0 : List ℕ := [336403946713009432,310662798350833899,336403946713009432,286987198041054579,339395271404236584,286987198041054579,336403946713009432,310662798350833899,336403946713009432,286987198041054579,339395271404236584,286987198041054579,336403946713009432,310662798350833899,336403946713009432,286987198041054579,339395271404236584,286987198041054579,336403946713009432,310662798350833899,336403946713009432,286987198041054579,339395271404236584,286987198041054579,336403946713009432,310662798350833899,336403946713009432]
theorem subLbs_M2_0_ok : ∀ a, 2 ≤ a → a ≤ 28 → (subMainLBNat cert_M2_0 10 a, a) ∈ subLbs_M2_0.zipIdx 2 := by
  have h : ∀ idx < 27, (subMainLBNat cert_M2_0 10 (2 + idx), 2 + idx) ∈ subLbs_M2_0.zipIdx 2 := by decide +kernel
  intro a ha1 ha2; have := h (a - 2) (by omega); rwa [show 2 + (a - 2) = a by omega] at this
def cached_M2_0 : List (ℕ × ℕ × ℤ) := eval% (buildDcList cert_M2_0 (nBOf cert_M2_0.uMax) 1)
set_option maxRecDepth 25000 in
theorem cached_M2_0_checked : (buildDcList cert_M2_0 (nBOf cert_M2_0.uMax) 1) = cached_M2_0 := by decide +kernel
def cached_M2_sub : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) := eval% ((subLbs_M2_0.zipIdx 2).map (fun (subLb, a) => (subLb, a, buildDcList cert_M2_0 10 a)))
set_option maxRecDepth 25000 in
theorem cached_M2_sub_checked : ((subLbs_M2_0.zipIdx 2).map (fun (subLb, a) => (subLb, a, buildDcList cert_M2_0 10 a))) = cached_M2_sub := by decide +kernel

end OMA.Finite542Modular
