import Mathlib

/-!
# Zero digits across a family of bases

A square and a translated block encode an arbitrary tail of a divisor list.
For a square-free multiplier, `exact_block` counts second digits. At multiplier
one, `every_target` counts all digits in the bases divisible by the modulus.
The selection theorems apply to any observable on positive integers. They
leave an explicit moment bound or a cumulative distribution bound to prove.
-/
namespace H1Methods.Arithmetic.DivisorRank
open Finset

def zeroCount (n : ℕ) := ∑ b ∈ Icc 2 (n+1), (Nat.digits b n).count 0

def digit (n b j : ℕ) : ℕ :=
  if b^(j+1) ≤ n ∧ n % b^(j+1) < b^j then 1 else 0

lemma digits {b n r : ℕ} (hb : 2 ≤ b) (hr : n < b^r) :
    (Nat.digits b n).count 0 = ∑ j ∈ range r, digit n b j := by
  have eq (x j : ℕ) : digit x b j =
      if x / b^j ≠ 0 ∧ x / b^j % b = 0 then 1 else 0 := by
    have pos : 0 < b^j := by positivity
    have hm : x / b^j % b = 0 ↔ x % b^(j+1) < b^j := by
      rw [pow_succ, ← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff_lt pos]
    simp only [digit, hm, ne_eq, Nat.div_eq_zero_iff_lt pos, not_lt]
    by_cases h : x < b^(j+1)
    · simp only [Nat.mod_eq_of_lt h]; split_ifs <;> omega
    · have := le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ j)) (not_lt.mp h)
      simp [this, not_lt.mp h]
  induction r generalizing n with
  | zero =>
    have : n = 0 := by simpa using hr
    simp [this]
  | succ r ih =>
    have hdiv : n / b < b^r := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), ← pow_succ]
      exact hr
    have shift (i : ℕ) : digit n b (i+1) = digit (n / b) b i := by
      simp only [eq, pow_succ', Nat.div_div_eq_div_mul]
    rw [sum_range_succ']
    simp_rw [shift]
    rw [← ih hdiv, eq]
    by_cases hn : n = 0
    · simp [hn]
    rw [Nat.digits_eq_cons_digits_div hb hn, List.count_cons]
    simp [hn]

/-- A square divisor gives a forced zero above a small offset. -/
theorem forced {D t d r : ℕ} (hd : d ∣ D) (ht : 0 < t) (hr : r < d) (hD : 0 < D) :
    d^2 ≤ D^2*t+r ∧ (D^2*t+r) % d^2 < d := by
  have dd : d^2 ∣ D^2*t := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _
  have h : d ≤ d^2 := by nlinarith
  constructor
  · exact (Nat.le_of_dvd (by positivity) dd).trans (Nat.le_add_right _ _)
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (hr.trans_le h)]
    exact hr

def upper (P a : ℕ) := P.divisors.filter (fun b => a < b)

/-- Sliding an integer threshold past distinct divisors never skips a value. -/
theorem threshold {P m : ℕ} (hp : 0 < P) (hm : 0 < m) (he : m ≤ P.divisors.card) :
    ∃ a < P, (upper P a).card = m := by
  have top : upper P 0 = P.divisors := by
    apply filter_true_of_mem
    intro b hb
    exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 hp
  have bot : upper P P = ∅ := by
    apply filter_false_of_mem
    intro b hb
    exact not_lt.mpr (Nat.le_of_dvd hp (Nat.mem_divisors.mp hb).1)
  have walk (u : ℕ) (h : (upper P u).card ≤ m) :
      ∃ a ≤ u, (upper P a).card = m := by
    induction u with
    | zero => exact ⟨0, le_rfl, le_antisymm h (by rwa [top])⟩
    | succ u ih =>
      by_cases hh : (upper P u).card ≤ m
      · obtain ⟨a, ha, eq⟩ := ih hh
        exact ⟨a, by omega, eq⟩
      have sub : upper P u ⊆ insert (u+1) (upper P (u+1)) := by
        intro d hd
        simp only [upper, mem_filter, mem_insert] at *
        exact or_iff_not_imp_left.mpr fun ne => ⟨hd.1, by omega⟩
      have eq := card_insert_of_notMem (show u+1 ∉ upper P (u+1) by simp [upper])
      have := card_le_card sub
      exact ⟨u+1, le_rfl, by omega⟩
  obtain ⟨a,ha,eq⟩ := walk P (by simp [bot])
  refine ⟨a, lt_of_le_of_ne ha ?_,eq⟩
  rintro rfl
  simp [bot] at eq
  omega

/-- For square-free t, the square divisors of P² t already come from P. -/
theorem cancel_sq {P t b : ℕ} (hp : 0 < P) (hs : Squarefree t) (h : b^2 ∣ P^2*t) :
    b ∣ P := by
  let d := b.gcd P
  have hp' : 0 < d := Nat.gcd_pos_of_pos_right _ hp
  have cp : (b/d).Coprime (P/d) := Nat.coprime_div_gcd_div_gcd hp'
  have e : d * (b/d) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have f : d * (P/d) = P := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h' : d^2 * (b/d)^2 ∣ d^2 * ((P/d)^2 * t) := by
    rw [← mul_assoc, ← mul_pow, ← mul_pow, e, f]
    exact h
  have a := (cp.pow 2 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp' 2) h')
  rw [pow_two] at a
  have one := Nat.isUnit_iff.mp (hs _ a)
  rw [one, mul_one] at e
  exact e ▸ (show d ∣ P from Nat.gcd_dvd_right _ _)

/-- For an offset in the a-th block of length L the zeros form a tail of
the ordered divisors of P. This is an equivalence, including composite bases. -/
theorem second {P L a u t b : ℕ} (hp : 0 < P) (ha : a < P) (hl : P < L)
    (hu : u < L) (ht : 0 < t) (hs : Squarefree t) (hb : b < L) :
    digit ((L*P)^2*t + (L*a+u)) (L*b) 1 = 1 ↔ b ∈ upper P a := by
  let r := L*a+u
  let x := (L*P)^2*t + r
  have lp : 0 < L := by omega
  have small : L*b < L^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hb lp
  have smallr : r < L^2 := by
    have := Nat.mul_le_mul_left L (show a+1 ≤ L by omega)
    rw [mul_add,mul_one] at this
    unfold r
    rw [pow_two]
    omega
  have cmp : r < L*b ↔ a < b := by
    constructor
    · intro h
      by_contra! hh
      have := Nat.mul_le_mul_left L hh
      unfold r at h
      omega
    · intro h
      have := Nat.mul_le_mul_left L h
      rw [Nat.mul_succ] at this
      unfold r
      omega
  simp only [digit, ite_eq_left_iff, Nat.reduceAdd, pow_one, Nat.zero_ne_one,
    imp_false, not_not, upper, mem_filter, Nat.mem_divisors, hp.ne', ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨_,hz⟩
    have e : x % (L*b)^2 = r := by
      have hd : L^2 ∣ (L*b)^2 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
      have hr := Nat.mod_mod_of_dvd x hd
      rw [Nat.mod_eq_of_lt (lt_trans hz small)] at hr
      have dd : L^2 ∣ (L*P)^2*t :=
        dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) _
      refine hr.trans ?_
      unfold x
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt smallr]
    have rb : r < L*b := e ▸ (show x % (L*b)^2 < L*b from hz)
    have e' : (L*P)^2*t+r ≡ 0+r [MOD (L*b)^2] := by
      rw [zero_add]
      exact e.trans (Nat.mod_eq_of_lt (lt_of_lt_of_le rb (Nat.le_self_pow (by decide) _))).symm
    have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' r e')
    have hB := cancel_sq (by positivity) hs dvd
    exact ⟨Nat.dvd_of_mul_dvd_mul_left lp hB,cmp.mp rb⟩
  · rintro ⟨dvd,h⟩
    exact forced (mul_dvd_mul_left _ dvd) ht (cmp.mpr h) (by positivity)

lemma small_count {n B : ℕ} (hb : 2 ≤ B) (hc : n < B^3) (nd : ¬ B ∣ n) :
    (Nat.digits B n).count 0 = digit n B 1 := by
  rw [digits hb hc]
  have h0 : digit n B 0 = 0 := by
    simp [digit, ← Nat.dvd_iff_mod_eq_zero, nd]
  have h2 : digit n B 2 = 0 := by simp [digit, hc.not_ge]
  simp [sum_range_succ, h0, h2]

lemma indicator {x B P a b : ℕ} (h : digit x B 1 = 1 ↔ b ∈ upper P a) :
    digit x B 1 = if b ∈ upper P a then 1 else 0 := by
  split
  · exact h.mpr (by assumption)
  · have hn := mt h.mp (by assumption)
    unfold digit at hn ⊢
    split at hn <;> simp_all

/-- For t = 1 this classifies every zero in every base divisible by L. -/
theorem all_multiples {P L a u b : ℕ} (hp : 0 < P) (ha : a < P) (hl : P^2 < L)
    (hu : u < L) (hu' : 0 < u) (hb : 0 < b) :
    (Nat.digits (L*b) ((L*P)^2 + (L*a+u))).count 0 = if b ∈ upper P a then 1 else 0 := by
  let n := (L*P)^2 + (L*a+u)
  have hl' : P < L := lt_of_le_of_lt (Nat.le_self_pow (by decide) _) hl
  have hL : 2 ≤ L := by omega
  have big : L ≤ L*b := Nat.le_mul_of_pos_right _ hb
  have hc : n < L^3 := by
    have small : L*a+u < L^2 := by
      have := Nat.mul_le_mul_left L (show a+1 ≤ L by omega)
      rw [Nat.mul_succ] at this
      rw [pow_two]
      omega
    calc
      n < L^2 * (P^2+1) := by unfold n; rw [mul_pow, mul_add, mul_one]; omega
      _ ≤ L^2 * L := Nat.mul_le_mul_left _ hl
      _ = L^3 := (pow_succ _ _).symm
  have nd : ¬ L ∣ n := by
    have h : L ∣ (L*P)^2 + L*a := dvd_add (dvd_pow (dvd_mul_right _ _) (by decide)) (dvd_mul_right _ _)
    unfold n
    rw [← add_assoc, Nat.dvd_add_right h]
    exact fun d => hu.not_ge (Nat.le_of_dvd hu' d)
  have hd : ¬ L*b ∣ n := fun d => nd (dvd_trans (dvd_mul_right _ _) d)
  rw [small_count (by omega : 2 ≤ L*b) (lt_of_lt_of_le hc (Nat.pow_le_pow_left big _)) hd]
  apply indicator
  by_cases sm : b < L
  · simpa only [mul_one] using second hp ha hl' hu (by decide : 0 < 1) squarefree_one sm
  have large : L^2 ≤ L*b := by rw [pow_two]; exact Nat.mul_le_mul_left L (by omega)
  have hn : n < (L*b)^2 := by
    rw [pow_succ] at hc
    rw [pow_two]
    exact lt_of_lt_of_le hc (Nat.mul_le_mul large big)
  have out : b ∉ upper P a := by
    intro h
    have := Nat.le_of_dvd hp (Nat.mem_divisors.mp (mem_filter.mp h).1).1
    omega
  simp [digit, hn.not_ge, out]

lemma sum_upper {P a N : ℕ} (hp : 0 < P) (h : P ≤ N) :
    (∑ b ∈ Icc 1 N, if b ∈ upper P a then 1 else 0) = (upper P a).card := by
  have sub : upper P a ⊆ Icc 1 N := by
    intro b hb
    have hd := (Nat.mem_divisors.mp (mem_filter.mp hb).1).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans h⟩
  have e : (Icc 1 N).filter (fun b => b ∈ upper P a) = upper P a :=
    Finset.ext fun _ => mem_filter.trans (and_iff_right_of_imp (fun hb => sub hb))
  rw [← sum_filter, e]
  simp

/-- The same block works simultaneously for all square-free multipliers. -/
theorem exact_block {P L m : ℕ} (hp : 0 < P) (hl : P < L) (hm : 0 < m)
    (he : m ≤ P.divisors.card) :
    ∃ a < P, ∀ u < L, ∀ t : ℕ, 0 < t → Squarefree t →
      (∑ b ∈ Icc 1 (L-1), digit ((L*P)^2*t + (L*a+u)) (L*b) 1) = m := by
  obtain ⟨a,ha,e⟩ := threshold hp hm he
  refine ⟨a,ha,fun u hu t ht hs => ?_⟩
  rw [← e, ← sum_upper hp (show P ≤ L-1 by omega)]
  exact sum_congr rfl fun b hb => indicator (second hp ha hl hu ht hs
    (by have := (mem_Icc.mp hb).2; omega))

/-- The sum ranges over all b with 1 ≤ L*b ≤ n+1. -/
theorem exact_family {P L m : ℕ} (hp : 0 < P) (hl : P^2 < L) (hm : 0 < m)
    (he : m ≤ P.divisors.card) :
    ∃ a < P, ∀ u : ℕ, 0 < u → u < L →
      let n := (L*P)^2 + (L*a+u)
      (∑ b ∈ Icc 1 ((n+1)/L), (Nat.digits (L*b) n).count 0) = m := by
  obtain ⟨a,ha,e⟩ := threshold hp hm he
  refine ⟨a,ha,fun u hu' hu => ?_⟩
  dsimp only
  have hl' : 0 < L := by omega
  have h : P ≤ ((L*P)^2 + (L*a+u)+1)/L := by
    rw [Nat.le_div_iff_mul_le hl', mul_comm P]
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) (L*P)) (by omega)
  rw [← e, ← sum_upper hp h]
  exact sum_congr rfl fun b hb => all_multiples hp ha hl hu hu' (mem_Icc.mp hb).1

/-- The target horizon and the size of the block can both be made arbitrarily large. -/
theorem every_target (H K : ℕ) :
    ∃ P L : ℕ, K < L ∧ P^2 < L ∧ ∀ m : ℕ, 0 < m → m ≤ H →
      ∃ a < P, ∀ u : ℕ, 0 < u → u < L →
        let n := (L*P)^2 + (L*a+u)
        (∑ b ∈ Icc 1 ((n+1)/L), (Nat.digits (L*b) n).count 0) = m := by
  let P := H.factorial
  have hp : 0 < P := Nat.factorial_pos H
  have sub : Icc 1 H ⊆ P.divisors := by
    intro b hb
    obtain ⟨h1,h2⟩ := mem_Icc.mp hb
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h1 h2,hp.ne'⟩
  have hc : H ≤ P.divisors.card := by simpa using card_le_card sub
  exact ⟨P,P^2+K+1,by omega,by omega,fun m hm hh => exact_family hp (by omega) hm (hh.trans hc)⟩

section Selection
variable (Z : ℕ → ℕ)

/-- Select a grid point after observing a common center, allowing a one-sided
error at the top rank. -/
theorem grid {m c E K : ℕ} (he : 0 < E) (hc : c / E ≤ K)
    (rows : ∀ i ≤ K, ∃ n : ℕ, 0 < n ∧ m ≤ Z n + i*E ∧
      Nat.dist (Z n + i*E) (m+c) < E) :
    ∃ n : ℕ, 0 < n ∧ m ≤ Z n ∧ Z n ≤ m+3*E := by
  let i := c/E - 1
  obtain ⟨n,hn,lo,near⟩ := rows i (by unfold i; omega)
  refine ⟨n,hn,?_⟩
  have lt := Nat.lt_div_mul_add (a := c) he
  have le : c/E*E ≤ c := by rw [mul_comm]; exact Nat.mul_div_le c E
  have window : (i = 0 ∧ c < E) ∨ (i*E + E ≤ c ∧ c < i*E + 2*E) := by
    by_cases h : c/E = 0
    · rw [h,zero_mul] at lt
      exact Or.inl ⟨by simp [i,h],by omega⟩
    have eq : c/E = i+1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)).symm
    rw [eq,add_mul,one_mul] at lt le
    exact Or.inr (by omega)
  rcases le_total (Z n + i*E) (m+c) with h | h
  · rw [Nat.dist_eq_sub_of_le h] at near
    rcases window with ⟨e,_⟩ | hw
    · rw [e,zero_mul] at lo
      omega
    · omega
  · rw [Nat.dist_eq_sub_of_le_right h] at near
    rcases window with ⟨e,_⟩ | hw
    · rw [e,zero_mul] at lo
      omega
    · omega

/-- A total second-moment budget over multipliers, ranks and offsets suffices.
No independence between the center and the offsets is assumed. -/
theorem from_moments {m E K r : ℕ} (he : 0 < E)
    (T : Finset ℕ) (U : ℕ → ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (center : ∀ t ∈ T, c t / E ≤ K)
    (many : ∀ t ∈ T, ∀ i ≤ K, r ≤ (U t i).card)
    (low : ∀ t ∈ T, ∀ i ≤ K, ∀ u ∈ U t i, 0 < x t i u ∧ m ≤ Z (x t i u) + i*E)
    (budget : (∑ t ∈ T, ∑ i ∈ range (K+1), ∑ u ∈ U t i,
        (Nat.dist (Z (x t i u) + i*E) (m+c t))^2) < T.card * (r * E^2)) :
    ∃ n : ℕ, 0 < n ∧ m ≤ Z n ∧ Z n ≤ m+3*E := by
  let cost := fun t i u => (Nat.dist (Z (x t i u) + i*E) (m+c t))^2
  have tot : (∑ t ∈ T, ∑ i ∈ range (K+1), ∑ u ∈ U t i, cost t i u)
      < ∑ _ ∈ T, r * E^2 := by simpa using budget
  obtain ⟨t,ht,cheap⟩ := exists_lt_of_sum_lt tot
  apply grid Z he (center t ht)
  intro i hi
  have one := single_le_sum (f := fun j => ∑ u ∈ U t j, cost t j u)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show i < K+1 by omega))
  have row : (∑ u ∈ U t i, cost t i u) < ∑ _ ∈ U t i, E^2 := by
    simp only [sum_const, smul_eq_mul]
    exact (one.trans_lt cheap).trans_le (Nat.mul_le_mul_right _ (many t ht i hi))
  obtain ⟨u,hu,small⟩ := exists_lt_of_sum_lt row
  obtain ⟨pos,lower⟩ := low t ht i hi u hu
  exact ⟨_,pos,lower,lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h 2)⟩

/-- F j k counts the samples at rank m-j whose excess is at most k. -/
def cdf (s : Finset ℕ) (x : ℕ → ℕ → ℕ) (m j k : ℕ) :=
  (s.filter fun u => Z (x j u) + j ≤ m + k).card

/-- A sum of one-sided changes in adjacent distributions below the endpoint
mass forces an exact hit. The absolute sizes of the offsets are unrestricted. -/
theorem exact_of_drift {m B : ℕ} (s : Finset ℕ) (x : ℕ → ℕ → ℕ)
    (pos : ∀ j ≤ B, ∀ u ∈ s, 0 < x j u)
    (start : ∀ u ∈ s, m < Z (x 0 u))
    (drift : (∑ j ∈ range B, (cdf Z s x m (j+1) j - cdf Z s x m j j)) <
      cdf Z s x m B B) :
    ∃ n : ℕ, 0 < n ∧ Z n = m := by
  by_contra bad
  have bound (k : ℕ) (hk : k ≤ B) : cdf Z s x m k k ≤
      ∑ j ∈ range k, (cdf Z s x m (j+1) j - cdf Z s x m j j) := by
    induction k with
    | zero =>
      have z := filter_false_of_mem (s := s) (p := fun u => Z (x 0 u) + 0 ≤ m+0)
        (fun u hu => by have := start u hu; omega)
      unfold cdf
      rw [z]
      simp
    | succ k ih =>
      have step : cdf Z s x m (k+1) (k+1) ≤ cdf Z s x m (k+1) k := by
        apply card_le_card
        intro u hu
        obtain ⟨mem,le⟩ := mem_filter.mp hu
        have ne : Z (x (k+1) u) ≠ m := fun h => bad ⟨_,pos _ hk _ mem,h⟩
        exact mem_filter.mpr ⟨mem,by omega⟩
      have prev := ih (by omega)
      rw [sum_range_succ]
      omega
  exact drift.not_ge (bound B le_rfl)

end Selection
end H1Methods.Arithmetic.DivisorRank
