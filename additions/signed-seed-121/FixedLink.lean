import Exclude
import SeedLink
import Fixed66
import FixedParity
namespace Window
open PowerSeries

theorem fromSample {a : Stream} (ha : UnitSigns a) {d len z : ℕ}
    (hw : len ≤ d+1) (ok : Correct a (d+1+len) [1,2,3,4,5,6,7,8,9] z)
    (t : ModCut.Tree)
    (test : valid (d+1) len (parity z (d+1) len) (seedPack (d+1)) t = true)
    (hf : ∀ i < d+1+len, coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) : ¬ agrees a d := by
  intro hs
  rw [← pack_eq hs] at test
  apply exclude ha _ (by omega : 0 < d+1) hw ok t test
  intro i hi
  have h := hf _ hi
  let ks := [1,2,3,4,5,6,7,8,9]
  rw [show Finset.Icc 1 9 = ks.toFinset by decide,List.prod_toFinset _ (by decide : ks.Nodup)] at h
  exact h

theorem correct132 {a : Stream} (ha : UnitSigns a) :
    Correct a 132 [1,2,3,4,5,6,7,8,9] 3401496592903091645647356031279720682747 := by
  have h9 := next ha (initial a 132) step132_9
  have h8 := next ha h9 step132_8
  have h7 := next ha h8 step132_7
  have h6 := next ha h7 step132_6
  have h5 := next ha h6 step132_5
  have h4 := next ha h5 step132_4
  have h3 := next ha h4 step132_3
  have h2 := next ha h3 step132_2
  exact next ha h2 step132_1

set_option maxHeartbeats 4000000 in
theorem seed66 : seedPack 67 = rootSeed66 := by decide +kernel

theorem fixed66 (a : Stream) (ha : UnitSigns a)
    (hf : ∀ i < 132, coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
      ({-1,0,1} : Set ℤ)) : ¬ agrees a 66 :=
  fromSample ha (len:=65) (by decide) (correct132 ha) proofSeed66
    (by rw [odd67,seed66]; exact validSeed66) hf

#print axioms fixed66
end Window
