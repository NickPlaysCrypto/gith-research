import Mathlib.NumberTheory.PowModTotient
namespace Direct
set_option maxHeartbeats 0
theorem via_factor {e d : ℕ} (lo : 1 < d) (hi : d < 2^e-5)
    (eq : 5 % d = 2^e % d) : ¬ Nat.Prime (2^e-5) := by
  intro hp
  have hd : d ∣ 2^e-5 := (Nat.modEq_iff_dvd' (by omega : 5 ≤ 2^e)).mp eq
  have := (Nat.dvd_prime hp).mp hd
  omega
theorem test23550 : ¬ Nat.Prime (2^23550-5) := via_factor (d:=2248221287131) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test23550
theorem test24232 : ¬ Nat.Prime (2^24232-5) := via_factor (d:=102181000879) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test24232
theorem test25312 : ¬ Nat.Prime (2^25312-5) := via_factor (d:=5004064421641) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test25312
theorem test25772 : ¬ Nat.Prime (2^25772-5) := via_factor (d:=770806492201) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test25772
theorem test28356 : ¬ Nat.Prime (2^28356-5) := via_factor (d:=139716495371) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test28356
theorem test32432 : ¬ Nat.Prime (2^32432-5) := via_factor (d:=3773004176789) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test32432
theorem test33160 : ¬ Nat.Prime (2^33160-5) := via_factor (d:=132911272961) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test33160
theorem test34832 : ¬ Nat.Prime (2^34832-5) := via_factor (d:=120250615189) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test34832
theorem test40572 : ¬ Nat.Prime (2^40572-5) := via_factor (d:=4050378806281) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test40572
theorem test45012 : ¬ Nat.Prime (2^45012-5) := via_factor (d:=1673882894209) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test45012
theorem test45098 : ¬ Nat.Prime (2^45098-5) := via_factor (d:=483047215201) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test45098
theorem test47960 : ¬ Nat.Prime (2^47960-5) := via_factor (d:=3022928162329) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test47960
theorem test51002 : ¬ Nat.Prime (2^51002-5) := via_factor (d:=1462144181761) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test51002
theorem test52868 : ¬ Nat.Prime (2^52868-5) := via_factor (d:=1313813887651) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test52868
theorem test56282 : ¬ Nat.Prime (2^56282-5) := via_factor (d:=217083415902361) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test56282
theorem test56692 : ¬ Nat.Prime (2^56692-5) := via_factor (d:=1605343889129) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test56692
theorem test58280 : ¬ Nat.Prime (2^58280-5) := via_factor (d:=16502728874591) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test58280
theorem test69472 : ¬ Nat.Prime (2^69472-5) := via_factor (d:=137182819785761) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test69472
theorem test71232 : ¬ Nat.Prime (2^71232-5) := via_factor (d:=1337039801501) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test71232
theorem test74066 : ¬ Nat.Prime (2^74066-5) := via_factor (d:=743246258509) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test74066
theorem test83970 : ¬ Nat.Prime (2^83970-5) := via_factor (d:=133359469921) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test83970
theorem test85548 : ¬ Nat.Prime (2^85548-5) := via_factor (d:=1479773089981) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test85548
theorem test87000 : ¬ Nat.Prime (2^87000-5) := via_factor (d:=140074920371) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test87000
theorem test87846 : ¬ Nat.Prime (2^87846-5) := via_factor (d:=1139000666051) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test87846
theorem test88030 : ¬ Nat.Prime (2^88030-5) := via_factor (d:=202918193609) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test88030
theorem test90438 : ¬ Nat.Prime (2^90438-5) := via_factor (d:=130632762131) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test90438
theorem test92066 : ¬ Nat.Prime (2^92066-5) := via_factor (d:=1167708773701) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test92066
theorem test95820 : ¬ Nat.Prime (2^95820-5) := via_factor (d:=206040430601) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test95820
theorem test95872 : ¬ Nat.Prime (2^95872-5) := via_factor (d:=514153942121) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test95872
theorem test96310 : ¬ Nat.Prime (2^96310-5) := via_factor (d:=20438134714201) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test96310
theorem test97580 : ¬ Nat.Prime (2^97580-5) := via_factor (d:=7370525043769) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test97580
theorem test98406 : ¬ Nat.Prime (2^98406-5) := via_factor (d:=11187388753291) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test98406
theorem test102456 : ¬ Nat.Prime (2^102456-5) := via_factor (d:=939041127331) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test102456
theorem test102938 : ¬ Nat.Prime (2^102938-5) := via_factor (d:=3370957830693650539) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test102938
theorem test112780 : ¬ Nat.Prime (2^112780-5) := via_factor (d:=2000645297899) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test112780
theorem test115268 : ¬ Nat.Prime (2^115268-5) := via_factor (d:=531781579009) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test115268
theorem test119556 : ¬ Nat.Prime (2^119556-5) := via_factor (d:=268000769401) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test119556
theorem test120736 : ¬ Nat.Prime (2^120736-5) := via_factor (d:=157361661881) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test120736
theorem test136562 : ¬ Nat.Prime (2^136562-5) := via_factor (d:=287387441009) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test136562
theorem test141132 : ¬ Nat.Prime (2^141132-5) := via_factor (d:=675627389119) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test141132
theorem test141880 : ¬ Nat.Prime (2^141880-5) := via_factor (d:=5867713057001) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test141880
theorem test149222 : ¬ Nat.Prime (2^149222-5) := via_factor (d:=539793824051) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test149222
theorem test154612 : ¬ Nat.Prime (2^154612-5) := via_factor (d:=845602190711) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test154612
theorem test155116 : ¬ Nat.Prime (2^155116-5) := via_factor (d:=6309419077889) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test155116
theorem test155812 : ¬ Nat.Prime (2^155812-5) := via_factor (d:=117922482019) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test155812
theorem test167856 : ¬ Nat.Prime (2^167856-5) := via_factor (d:=26680006623311) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test167856
theorem test170536 : ¬ Nat.Prime (2^170536-5) := via_factor (d:=18877476931799) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test170536
theorem test170900 : ¬ Nat.Prime (2^170900-5) := via_factor (d:=127026785321) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test170900
theorem test178056 : ¬ Nat.Prime (2^178056-5) := via_factor (d:=2210305060921) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test178056
theorem test191978 : ¬ Nat.Prime (2^191978-5) := via_factor (d:=227375038699) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test191978
theorem test198062 : ¬ Nat.Prime (2^198062-5) := via_factor (d:=6082379239561) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test198062
theorem test225892 : ¬ Nat.Prime (2^225892-5) := via_factor (d:=2094172772701) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test225892
theorem test231970 : ¬ Nat.Prime (2^231970-5) := via_factor (d:=578190288391) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test231970
end Direct
