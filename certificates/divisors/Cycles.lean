import Mathlib.NumberTheory.PowModTotient

namespace ShortOrder

-- The exponent r need not be prime, minimal, or coprime to n-1.
theorem obstruction {n x r : ℕ} (lo : 1 < x) (hi : x < n)
    (cycle : x ^ r % n = 1) (bad : x ^ ((n-1) % r) % n ≠ 1) :
    ¬ Nat.Prime n := by
  intro hp
  have hn : 1 < n := hp.one_lt
  have hcop : x.Coprime n := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd (by omega) hd)
  have hf := Nat.pow_totient_mod_eq_one hn hcop
  rw [Nat.totient_prime hp] at hf
  have step : x ^ (n-1) % n = x ^ ((n-1) % r) % n := by
    calc
      _ = x ^ ((n-1)%r + r*((n-1)/r)) % n := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ r), cycle, one_pow,
          Nat.mod_eq_of_lt hn, mul_one, Nat.mod_mod]
  exact bad (step.symm.trans hf)

-- Binary powering inside the kernel, only at short exponents.
def red (n x : ℕ) : ℕ → ℕ
  | 0 => 1 % n
  | k+1 =>
    let y := red n x ((k+1)/2)
    let z := (y*y) % n
    if (k+1)%2 = 0 then z else (z*x) % n
termination_by i => i

theorem red_ok (n x i : ℕ) : red n x i = x^i % n := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [red, pow_zero]
    | succ k =>
      rw [red, ih _ (by omega)]
      rw [← Nat.mul_mod, ← pow_two, ← pow_mul]
      split
      · congr 2; omega
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 2; omega

theorem witness {n x r : ℕ} (lo : 1 < x) (hi : x < n)
    (cycle : red n x r = 1) (bad : red n x ((n-1) % r) ≠ 1) :
    ¬ Nat.Prime n := by
  rw [red_ok] at cycle bad
  exact obstruction lo hi cycle bad

#print axioms witness
end ShortOrder

namespace ShortOrder
set_option maxRecDepth 8000
set_option maxHeartbeats 0
theorem c23550 : ¬ Nat.Prime (2^23550-5) :=
  witness (x := (1+((2^23550-5)*194841792357)/2248221287131)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c23550
theorem c24232 : ¬ Nat.Prime (2^24232-5) :=
  witness (x := (1+((2^24232-5)*101065831495)/102181000879)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c24232
theorem c25312 : ¬ Nat.Prime (2^25312-5) :=
  witness (x := (1+((2^25312-5)*3521510679775)/5004064421641)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c25312
theorem c25772 : ¬ Nat.Prime (2^25772-5) :=
  witness (x := (1+((2^25772-5)*469459389401)/770806492201)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c25772
theorem c28356 : ¬ Nat.Prime (2^28356-5) :=
  witness (x := (1+((2^28356-5)*116107276811)/139716495371)) (r := 53) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c28356
theorem c32432 : ¬ Nat.Prime (2^32432-5) :=
  witness (x := (1+((2^32432-5)*385718314545)/3773004176789)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c32432
theorem c33160 : ¬ Nat.Prime (2^33160-5) :=
  witness (x := (1+((2^33160-5)*67695368295)/132911272961)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c33160
theorem c34832 : ¬ Nat.Prime (2^34832-5) :=
  witness (x := (1+((2^34832-5)*21588630277)/120250615189)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c34832
theorem c40572 : ¬ Nat.Prime (2^40572-5) :=
  witness (x := (1+((2^40572-5)*2489100796221)/4050378806281)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c40572
theorem c45012 : ¬ Nat.Prime (2^45012-5) :=
  witness (x := (1+((2^45012-5)*1247152446824)/1673882894209)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c45012
theorem c45098 : ¬ Nat.Prime (2^45098-5) :=
  witness (x := (1+((2^45098-5)*471979410489)/483047215201)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c45098
theorem c47960 : ¬ Nat.Prime (2^47960-5) :=
  witness (x := (1+((2^47960-5)*615940010191)/3022928162329)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c47960
theorem c51002 : ¬ Nat.Prime (2^51002-5) :=
  witness (x := (1+((2^51002-5)*518369835668)/1462144181761)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c51002
theorem c52868 : ¬ Nat.Prime (2^52868-5) :=
  witness (x := (1+((2^52868-5)*311344643206)/1313813887651)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c52868
theorem c56282 : ¬ Nat.Prime (2^56282-5) :=
  witness (x := (1+((2^56282-5)*115551549426601)/217083415902361)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c56282
theorem c56692 : ¬ Nat.Prime (2^56692-5) :=
  witness (x := (1+((2^56692-5)*242858958331)/1605343889129)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c56692
theorem c58280 : ¬ Nat.Prime (2^58280-5) :=
  witness (x := (1+((2^58280-5)*2748394588703)/16502728874591)) (r := 7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c58280
theorem c69472 : ¬ Nat.Prime (2^69472-5) :=
  witness (x := (1+((2^69472-5)*106705532331239)/137182819785761)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c69472
theorem c71232 : ¬ Nat.Prime (2^71232-5) :=
  witness (x := (1+((2^71232-5)*413885781030)/1337039801501)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c71232
theorem c74066 : ¬ Nat.Prime (2^74066-5) :=
  witness (x := (1+((2^74066-5)*306005949334)/743246258509)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c74066
theorem c83970 : ¬ Nat.Prime (2^83970-5) :=
  witness (x := (1+((2^83970-5)*118282955233)/133359469921)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c83970
theorem c85548 : ¬ Nat.Prime (2^85548-5) :=
  witness (x := (1+((2^85548-5)*859572088371)/1479773089981)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c85548
theorem c87000 : ¬ Nat.Prime (2^87000-5) :=
  witness (x := (1+((2^87000-5)*96688101406)/140074920371)) (r := 7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c87000
theorem c87846 : ¬ Nat.Prime (2^87846-5) :=
  witness (x := (1+((2^87846-5)*1079462338995)/1139000666051)) (r := 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c87846
theorem c88030 : ¬ Nat.Prime (2^88030-5) :=
  witness (x := (1+((2^88030-5)*160645351311)/202918193609)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c88030
theorem c90438 : ¬ Nat.Prime (2^90438-5) :=
  witness (x := (1+((2^90438-5)*125935288959)/130632762131)) (r := 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c90438
theorem c92066 : ¬ Nat.Prime (2^92066-5) :=
  witness (x := (1+((2^92066-5)*467491145509)/1167708773701)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c92066
theorem c95820 : ¬ Nat.Prime (2^95820-5) :=
  witness (x := (1+((2^95820-5)*193238019781)/206040430601)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c95820
theorem c95872 : ¬ Nat.Prime (2^95872-5) :=
  witness (x := (1+((2^95872-5)*434218506178)/514153942121)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c95872
theorem c96310 : ¬ Nat.Prime (2^96310-5) :=
  witness (x := (1+((2^96310-5)*11762106426563)/20438134714201)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c96310
theorem c97580 : ¬ Nat.Prime (2^97580-5) :=
  witness (x := (1+((2^97580-5)*4248538470028)/7370525043769)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c97580
theorem c98406 : ¬ Nat.Prime (2^98406-5) :=
  witness (x := (1+((2^98406-5)*6950168389071)/11187388753291)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c98406
theorem c102456 : ¬ Nat.Prime (2^102456-5) :=
  witness (x := (1+((2^102456-5)*280051038808)/939041127331)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c102456
theorem c102938 : ¬ Nat.Prime (2^102938-5) :=
  witness (x := (1+((2^102938-5)*741622089870232270)/3370957830693650539)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c102938
theorem c112780 : ¬ Nat.Prime (2^112780-5) :=
  witness (x := (1+((2^112780-5)*1723048287019)/2000645297899)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c112780
theorem c115268 : ¬ Nat.Prime (2^115268-5) :=
  witness (x := (1+((2^115268-5)*406002334090)/531781579009)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c115268
theorem c119556 : ¬ Nat.Prime (2^119556-5) :=
  witness (x := (1+((2^119556-5)*4815852934)/268000769401)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c119556
theorem c120736 : ¬ Nat.Prime (2^120736-5) :=
  witness (x := (1+((2^120736-5)*89564382882)/157361661881)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c120736
theorem c136562 : ¬ Nat.Prime (2^136562-5) :=
  witness (x := (1+((2^136562-5)*40199396440)/287387441009)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c136562
theorem c141132 : ¬ Nat.Prime (2^141132-5) :=
  witness (x := (1+((2^141132-5)*93493490205)/675627389119)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c141132
theorem c141880 : ¬ Nat.Prime (2^141880-5) :=
  witness (x := (1+((2^141880-5)*3518397059880)/5867713057001)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c141880
theorem c149222 : ¬ Nat.Prime (2^149222-5) :=
  witness (x := (1+((2^149222-5)*369520244837)/539793824051)) (r := 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c149222
theorem c154612 : ¬ Nat.Prime (2^154612-5) :=
  witness (x := (1+((2^154612-5)*773216714850)/845602190711)) (r := 307) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c154612
theorem c155116 : ¬ Nat.Prime (2^155116-5) :=
  witness (x := (1+((2^155116-5)*4929550484034)/6309419077889)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c155116
theorem c155812 : ¬ Nat.Prime (2^155812-5) :=
  witness (x := (1+((2^155812-5)*67207961087)/117922482019)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c155812
theorem c167856 : ¬ Nat.Prime (2^167856-5) :=
  witness (x := (1+((2^167856-5)*17471933776096)/26680006623311)) (r := 23) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c167856
theorem c170536 : ¬ Nat.Prime (2^170536-5) :=
  witness (x := (1+((2^170536-5)*2640423727759)/18877476931799)) (r := 83) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c170536
theorem c170900 : ¬ Nat.Prime (2^170900-5) :=
  witness (x := (1+((2^170900-5)*40060392082)/127026785321)) (r := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c170900
theorem c178056 : ¬ Nat.Prime (2^178056-5) :=
  witness (x := (1+((2^178056-5)*969918595270)/2210305060921)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c178056
theorem c191978 : ¬ Nat.Prime (2^191978-5) :=
  witness (x := (1+((2^191978-5)*172016206557)/227375038699)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c191978
theorem c198062 : ¬ Nat.Prime (2^198062-5) :=
  witness (x := (1+((2^198062-5)*41178398188)/6082379239561)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c198062
theorem c225892 : ¬ Nat.Prime (2^225892-5) :=
  witness (x := (1+((2^225892-5)*1188724798572)/2094172772701)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c225892
theorem c231970 : ¬ Nat.Prime (2^231970-5) :=
  witness (x := (1+((2^231970-5)*544060415763)/578190288391)) (r := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms c231970
end ShortOrder
