import Contractible

/-!
An integer weighted counting proof of the alphabet-4096 construction.
Each collision receives weight four. A word can be appended by exhaustive
search while the total candidate weight falls short of the barrier.
-/
namespace Switch.Code
open Finset

abbrev Word (l : ℕ) := Fin l → Fin 4096

variable {l B : ℕ}

def hits (x y : Word l) : ℕ := (univ.filter (fun i => x i = y i)).card

theorem hitsSymm (x y : Word l) : hits x y = hits y x := by
  simp only [hits, eq_comm]

theorem hitsSelf (x : Word l) : hits x x = l := by simp [hits]

theorem oneSite (a : Fin 4096) :
    (∑ b : Fin 4096, if a = b then 4 else (1 : ℕ)) = 4099 := by
  have split (b : Fin 4096) :
      (if a = b then 4 else (1 : ℕ)) = (if a = b then 3 else 0) + 1 := by
    split <;> rfl
  simp only [split, sum_add_distrib]
  simp

theorem weight (x : Word l) : ∑ y : Word l, (4 : ℕ) ^ hits x y = 4099^l := by
  have factor (y : Word l) : (4 : ℕ)^hits x y = ∏ i, if x i = y i then 4 else 1 := by
    rw [hits, ← Finset.prod_const, Finset.prod_filter]
  simp_rw [factor]
  rw [← Fintype.prod_sum (fun i b => if x i = b then (4 : ℕ) else 1)]
  simp [oneSite]

theorem total (C : Fin B → Word l) :
    (∑ y : Word l, ∑ j, (4 : ℕ)^hits (C j) y) = B * 4099^l := by
  rw [sum_comm]
  simp [weight]

theorem extendCode (C : Fin B → Word l) {t : ℕ}
    (room : B * 4099^l < 4096^l * 4^t) :
    ∃ y : Word l, ∀ j, hits (C j) y < t := by
  by_contra! no
  have h (y : Word l) : (4 : ℕ)^t ≤ ∑ j, (4 : ℕ)^hits (C j) y := by
    obtain ⟨j,hj⟩ := no y
    exact (Nat.pow_le_pow_right (by decide : 0 < 4) hj).trans
      (single_le_sum (f:=fun j => (4:ℕ)^hits (C j) y) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have bad := sum_le_sum (s:=univ) (fun y _ => h y)
  rw [total, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at bad
  exact (not_le_of_gt room) bad

theorem greedy {t : ℕ} (room : B * 4099^l < 4096^l * 4^t) :
    ∃ C : Fin B → Word l, ∀ i j, i ≠ j → hits (C i) (C j) < t := by
  induction B with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ B ih =>
    have enough := lt_of_le_of_lt (Nat.mul_le_mul_right (4099^l) (Nat.le_succ B)) room
    obtain ⟨C,hC⟩ := ih enough
    obtain ⟨y,hy⟩ := extendCode C enough
    refine ⟨Fin.cons y C, ?_⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rw [Fin.cons_zero, Fin.cons_succ, hitsSymm]; exact hy _
    · rw [Fin.cons_zero, Fin.cons_succ]; exact hy _
    · rw [Fin.cons_succ, Fin.cons_succ]
      exact hC _ _ (fun e => ne (congrArg Fin.succ e))

theorem siteBudget : (4099 : ℕ)^400 ≤ 2 * 4096^400 := by decide +kernel

set_option exponentiation.threshold 400 in
theorem weightBudget {t : ℕ} (lo : l ≤ 400*t) :
    (4099 : ℕ)^l ≤ 2^t * 4096^l := by
  let d := 400*t-l
  have eq : l + d = 400*t := Nat.add_sub_of_le lo
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (4096:ℕ)^d)
  calc
    _ ≤ 4099^l * 4099^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (4099^400)^t := by rw [← Nat.pow_add,eq,Nat.pow_mul]
    _ ≤ (2 * 4096^400)^t := Nat.pow_le_pow_left siteBudget _
    _ = _ := by rw [mul_pow, ← Nat.pow_mul, ← eq, Nat.pow_add, mul_assoc]

theorem roomBound {t : ℕ} (lo : l ≤ 400*t) (hi : B < 2^t) :
    B * 4099^l < 4096^l * 4^t := by
  calc
    _ < 2^t * 4099^l := Nat.mul_lt_mul_of_pos_right hi (by positivity)
    _ ≤ 2^t * (2^t * 4096^l) := Nat.mul_le_mul_left _ (weightBudget lo)
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_comm]; rfl

/-- The chosen exponent rounds a logarithmic target up to a power of four. -/
def exponent (B : ℕ) : ℕ := Nat.log 4 (400 * Nat.log 2 (B+2)) + 1

theorem lengthBounds (B : ℕ) :
    400 * Nat.log 2 (B+2) < 4^exponent B ∧
    4^exponent B ≤ 1600 * Nat.log 2 (B+2) := by
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  · have h : 0 < Nat.log 2 (B+2) := Nat.log_pos (by decide) (by omega)
    have p := Nat.pow_log_le_self 4 (x:=400 * Nat.log 2 (B+2)) (by omega)
    rw [exponent, pow_succ]
    omega

theorem words (B : ℕ) :
    ∃ C : Fin B → Word (4^exponent B), ∀ i j, i ≠ j →
      hits (C i) (C j) ≤ 4^exponent B / 400 := by
  let n := 4^exponent B
  let t := n/400 + 1
  have lo : n ≤ 400*t := by dsimp [t]; omega
  have h : 400 * Nat.log 2 (B+2) < n := (lengthBounds B).1
  have gap : (Nat.log 2 (B+2)).succ ≤ t := by dsimp [t]; omega
  have hi : B < 2^t := lt_of_lt_of_le
    (lt_trans (by omega : B < B+2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
    (Nat.pow_le_pow_right (by decide) gap)
  obtain ⟨C,hC⟩ := greedy (roomBound lo hi)
  exact ⟨C, fun i j h => Nat.le_of_lt_succ (hC i j h)⟩

/-- One standard basis coordinate per symbol, scaled by 2⁻ᵏ. -/
abbrev Axis (k : ℕ) := Fin (4^k) × Fin 4096
def embed {k : ℕ} (x : Word (4^k)) (p : Axis k) : ℚ :=
  if p.2 = x p.1 then ((2 : ℚ)^k)⁻¹ else 0

def inner {A : Type} [Fintype A] (v w : A → ℚ) : ℚ := ∑ p, v p * w p

variable {k : ℕ}

theorem innerSite (x y : Word (4^k)) (i : Fin (4^k)) :
    ∑ b, embed x (i,b) * embed y (i,b) =
      if x i = y i then ((4 : ℚ)^k)⁻¹ else 0 := by
  simp only [embed, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  split
  · rw [← mul_inv, ← mul_pow]
    norm_num
  · exact mul_zero _

theorem innerFormula (x y : Word (4^k)) :
    inner (embed x) (embed y) = (hits x y : ℚ) / (4:ℚ)^k := by
  rw [inner,Fintype.sum_prod_type]
  simp_rw [innerSite]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rfl

theorem normOne (x : Word (4^k)) : inner (embed x) (embed x) = 1 := by
  rw [innerFormula, hitsSelf]
  push_cast
  exact div_self (by positivity)

theorem correlation (x y : Word (4^k)) (h : hits x y ≤ 4^k / 400) :
    |inner (embed x) (embed y)| ≤ 1 / 400 := by
  rw [innerFormula,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 400)).mp h

theorem dimension (B : ℕ) :
    Fintype.card (Axis (exponent B)) ≤ 6553600 * Nat.log 2 (B+2) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h := (lengthBounds B).2
  omega

/-- A uniform rational code with explicit logarithmic dimension.
    No assumption about the number of blocks or a minimum size. -/
theorem rationalCode (B : ℕ) :
    ∃ (k : ℕ) (C : Fin B → Word (4^k)),
      Fintype.card (Axis k) ≤ 6553600 * Nat.log 2 (B+2) ∧
      (∀ i, inner (embed (C i)) (embed (C i)) = 1) ∧
      ∀ i j, i ≠ j → hits (C i) (C j) ≤ 4^k/400 ∧
        |inner (embed (C i)) (embed (C j))| ≤ 1/400 := by
  obtain ⟨C,hC⟩ := words B
  exact ⟨exponent B,C,dimension B,fun _ => normOne _,fun i j h =>
    ⟨hC i j h, correlation _ _ (hC i j h)⟩⟩

/-! Each channel is one color and one component of its four-square vector.
A channel contains at most one active block at each vertex. The block name
on a zero channel may be arbitrary. -/

variable {U : Type} [Fintype U]

def original (i : U → Fin B) (x : U → ℚ) (p : U × Fin B) : ℚ :=
  if p.2 = i p.1 then x p.1 else 0

def pack (C : Fin B → Word (4^k)) (i : U → Fin B) (x : U → ℚ) (p : U × Axis k) : ℚ :=
  x p.1 * embed (C (i p.1)) p.2

theorem originalInner (i j : U → Fin B) (x y : U → ℚ) :
    inner (original i x) (original j y) = ∑ a, if i a = j a then x a * y a else 0 := by
  rw [inner,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp only [original,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  split <;> simp

theorem originalEnergy (i : U → Fin B) (x : U → ℚ) :
    inner (original i x) (original i x) = ∑ a, x a ^ 2 := by
  simp [originalInner,pow_two]

theorem packInner (C : Fin B → Word (4^k)) (i j : U → Fin B) (x y : U → ℚ) :
    inner (pack C i x) (pack C j y) =
      ∑ a, x a * y a * inner (embed (C (i a))) (embed (C (j a))) := by
  rw [inner,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [inner, mul_sum]
  apply sum_congr rfl
  intro b _
  exact mul_mul_mul_comm _ _ _ _

theorem exactPair (C : Fin B → Word (4^k)) (i j : U → Fin B) (x y : U → ℚ)
    (protect : ∀ a, x a ≠ 0 → y a ≠ 0 → i a = j a) :
    inner (pack C i x) (pack C j y) = inner (original i x) (original j y) := by
  rw [packInner,originalInner]
  apply sum_congr rfl
  intro a _
  by_cases hx : x a = 0
  · simp [hx]
  by_cases hy : y a = 0
  · simp [hy]
  simp [protect a hx hy,normOne]

theorem exactNorm (C : Fin B → Word (4^k)) (i : U → Fin B) (x : U → ℚ) :
    inner (pack C i x) (pack C i x) = inner (original i x) (original i x) :=
  exactPair C i i x x (fun _ _ _ => rfl)

theorem channelError (a b c : ℚ) (hc : |c| ≤ 1/400) :
    |a*b*c| ≤ (a^2 + b^2) * (1/800) := by
  have h := sq_nonneg (|a|-|b|)
  rw [sub_sq,sq_abs,sq_abs] at h
  rw [abs_mul,abs_mul]
  have le := mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg a) (abs_nonneg b))
  linarith only [h,le]

theorem packError (C : Fin B → Word (4^k))
    (small : ∀ i j, i ≠ j → hits (C i) (C j) ≤ 4^k/400)
    (i j : U → Fin B) (x y : U → ℚ) :
    |inner (pack C i x) (pack C j y) - inner (original i x) (original j y)| ≤
      (inner (original i x) (original i x) + inner (original j y) (original j y)) * (1/800) := by
  rw [packInner, originalEnergy, originalEnergy, originalInner, ← sum_sub_distrib,
    ← sum_add_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  by_cases eq : i a = j a
  · simp only [eq, if_true, normOne, mul_one, sub_self, abs_zero]
    positivity
  · rw [if_neg eq, sub_zero]
    exact channelError _ _ _ (correlation _ _ (small _ _ eq))

/-- The rational scalar r accounts for the unmodified coordinates.
    The value 114 is the exact dot-product threshold at distance 58. -/
theorem cleared (C : Fin B → Word (4^k))
    (small : ∀ i j, i ≠ j → hits (C i) (C j) ≤ 4^k/400)
    (i j : U → Fin B) (x y : U → ℚ) (r : ℚ)
    (hx : inner (original i x) (original i x) ≤ 1796)
    (hy : inner (original j y) (original j y) ≤ 1796)
    (gap : r + inner (original i x) (original j y) ≤ 109) :
    r + inner (pack C i x) (pack C j y) < 114 := by
  have h := (abs_sub_le_iff.mp (packError C small i j x y)).1
  linarith only [h,hx,hy,gap]

theorem packedDimension (U : Type) [Fintype U] (B : ℕ) :
    Fintype.card (U × Axis (exponent B)) ≤
      Fintype.card U * (6553600 * Nat.log 2 (B+2)) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (dimension B)

theorem injectiveWords (C : Fin B → Word (4^k))
    (small : ∀ i j, i ≠ j → hits (C i) (C j) ≤ 4^k/400) : Function.Injective C := by
  intro i j eq
  by_contra ne
  have hh := small i j ne
  rw [eq, hitsSelf] at hh
  have pos : 0 < (4:ℕ)^k := by positivity
  omega

theorem logScale {n m : ℕ} (h : B ≤ n*m) :
    Nat.log 2 (B+2) ≤ (Nat.log 2 (m+1) + 2) * Nat.log 2 (n+2) := by
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)
  have c := Nat.mul_lt_mul_of_le_of_lt a.le b (by positivity)
  rw [← Nat.pow_add] at c
  have d : B+2 ≤ (n+2)*(m+1) := by nlinarith
  have e := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt d c)
  have f : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have g := Nat.mul_le_mul_left (Nat.log 2 (m+1)+1) f
  nlinarith

variable {V : Type} [Fintype V]

/-- Every block occurs in some channel at some point. Discard unused
    blocks before coding. The number of channels is the only prefactor. -/
theorem pointDimension (i : V → U → Fin B) (used : ∀ b, ∃ v a, i v a = b) :
    Fintype.card (U × Axis (exponent B)) ≤
    Fintype.card U * (6553600 * ((Nat.log 2 (Fintype.card U+1) + 2) *
      Nat.log 2 (Fintype.card V+2))) := by
  have surj : Function.Surjective (fun p : V × U => i p.1 p.2) := by
    intro b
    obtain ⟨v,a,h⟩ := used b
    exact ⟨(v,a),h⟩
  have h := Fintype.card_le_of_surjective _ surj
  rw [Fintype.card_fin, Fintype.card_prod] at h
  exact (packedDimension U B).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (logScale h)))

/-- The exact coordinates (such as palettes and the moving rectangle)
    contribute the same scalar R to the old and the packed dot products.
    This statement concerns the stationary part of a cloud. -/
theorem compression (i : V → U → Fin B) (x : V → U → ℚ)
    (used : ∀ b, ∃ v a, i v a = b)
    (budget : ∀ v, inner (original (i v) (x v)) (original (i v) (x v)) ≤ 1796) :
    Fintype.card (U × Axis (exponent B)) ≤
      Fintype.card U * (6553600 * ((Nat.log 2 (Fintype.card U+1) + 2) *
        Nat.log 2 (Fintype.card V+2))) ∧
    ∃ C : Fin B → Word (4^exponent B), Function.Injective C ∧
      (∀ v, inner (pack C (i v) (x v)) (pack C (i v) (x v)) =
        inner (original (i v) (x v)) (original (i v) (x v))) ∧
      (∀ v w, (∀ a, x v a ≠ 0 → x w a ≠ 0 → i v a = i w a) →
        inner (pack C (i v) (x v)) (pack C (i w) (x w)) =
          inner (original (i v) (x v)) (original (i w) (x w))) ∧
      ∀ v w (R : ℚ), R + inner (original (i v) (x v)) (original (i w) (x w)) ≤ 109 →
        R + inner (pack C (i v) (x v)) (pack C (i w) (x w)) < 114 := by
  obtain ⟨C,hC⟩ := words B
  exact ⟨pointDimension i used,C,injectiveWords C hC,fun _ => exactNorm _ _ _,
    fun _ _ => exactPair _ _ _ _ _,fun v w R => cleared C hC _ _ _ _ R (budget v) (budget w)⟩

end Switch.Code
