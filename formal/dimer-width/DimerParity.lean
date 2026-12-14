import DimerParity.Products
import DimerParity.Lift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
A fixed-activity lower bound for the open bilayer dimer model.
The proof uses an operator action on the full masks in characteristic two.
The variable k counts the levels after the initial cube roots of unity.
-/
open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
open Parity

/-- The product bound holds even for multiples of the indicated period in the
transverse boundary condition. The recurrence may start at any finite delay. -/
theorem odd_ratio_bound {p q w : ℕ} (hp : Odd p) (hq : Odd q)
    (k : ℕ) (hw : 3^(k+1) ∣ w+1)
    (r N : ℕ) (c : ℕ → ℝ) (h : Recurs (partition w (p/q : ℝ)) r N c) :
    2 * (∏ i ∈ range k, (2 * 3^(i+1) + 1)) ≤ r := by
  have hd : 3 ∣ w+1 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hw
  have : NeZero w := ⟨by omega⟩
  obtain ⟨s,G,hs,hG,he⟩ := Parity.build (K := AlgebraicClosure (ZMod 2)) k hw
  have hh : ∀ t ∈ insert 0 s, mode w t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact zero_mode hd
    exact (hs t ht).1
  have hn : 0 ∉ s := fun h0 => (hs 0 h0).2.1 rfl
  have hb := order_of_modes hp hq hh hn G (fun g hg => (hG g hg).2.1)
    (fun g hg => (hG g hg).1) h
  rw [he] at hb
  exact hb

/-- The explicit bound in the manuscript, indexed by k+1. -/
theorem fixed_activity {p q : ℕ} (hp : Odd p) (hq : Odd q) (k r N : ℕ)
    (c : ℕ → ℝ) (h : Recurs (partition (3^(k+1)-1) (p/q : ℝ)) r N c) :
    2^(k+1) * 3^((k+1)*k/2) ≤ 2 * (∏ i ∈ range k, (2 * 3^(i+1) + 1)) ∧
    2 * (∏ i ∈ range k, (2 * 3^(i+1) + 1)) ≤ r := by
  constructor
  · have hs : ∑ i ∈ range k, (i+1) = (k+1)*k/2 := by
      have he := sum_range_id (k+1)
      rw [sum_range_succ', Nat.add_sub_cancel] at he
      simpa using he
    have hle : (∏ i ∈ range k, 2 * 3^(i+1)) ≤ ∏ i ∈ range k, (2 * 3^(i+1) + 1) :=
      prod_le_prod' (fun _ _ => Nat.le_succ _)
    rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, hs] at hle
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ hle
  · apply odd_ratio_bound hp hq k _ r N c h
    rw [Nat.sub_add_cancel (show 1 ≤ 3^(k+1) from Nat.succ_le_of_lt (by positivity))]

/-- Every sufficiently late width on the subsequence forces an order exceeding
C times (w+1)^D, with an explicit threshold independent of the activity. -/
theorem odd_ratio_superpolynomial {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (C D k : ℕ) (hk : 2*(C+D+1) ≤ k)
    (r N : ℕ) (c : ℕ → ℝ) (h : Recurs (partition (3^(k+1)-1) (p/q : ℝ)) r N c) :
    C * (3^(k+1))^D < r := by
  have hr := fixed_activity hp hq k r N c h
  have e : C + (k+1)*D < (k+1)*k/2 := by
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith [Nat.mul_le_mul_left (k+1) hk]
  calc
    _ ≤ 3^C * (3^(k+1))^D := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1 < 3)).le
    _ = 3^(C+(k+1)*D) := by rw [pow_add 3 C, pow_mul]
    _ < 3^((k+1)*k/2) := Nat.pow_lt_pow_right (by decide) e
    _ ≤ 2^(k+1) * 3^((k+1)*k/2) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ r := hr.1.trans hr.2

theorem unit_superpolynomial (C D k : ℕ) (hk : 2*(C+D+1) ≤ k)
    (r N : ℕ) (c : ℕ → ℝ) (h : Recurs (partition (3^(k+1)-1) 1) r N c) :
    C * (3^(k+1))^D < r := by
  exact odd_ratio_superpolynomial (p := 1) (q := 1) (by decide) (by decide) C D k hk r N c
    (by simpa using h)

/-- No polynomial-size family of eventual homogeneous real recurrences at unit weight. -/
theorem no_polynomial_order :
    ¬ ∃ C D : ℕ, ∀ w : ℕ, ∃ r N : ℕ, ∃ c : ℕ → ℝ,
      r ≤ C * (w+1)^D ∧ Recurs (partition w 1) r N c := by
  rintro ⟨C,D,h⟩
  let k := 2*(C+D+1)
  obtain ⟨r,N,c,hr,hc⟩ := h (3^(k+1)-1)
  rw [Nat.sub_add_cancel (show 1 ≤ 3^(k+1) from Nat.succ_le_of_lt (by positivity))] at hr
  exact (unit_superpolynomial C D k le_rfl r N c hc).not_ge hr

lemma polynomial_majorant (P : Polynomial ℝ) :
    ∃ C D : ℕ, ∀ w : ℕ, P.eval (w : ℝ) ≤ ((C*(w+1)^D : ℕ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,hp⟩ := hp
    obtain ⟨c,d,hq⟩ := hq
    refine ⟨a+c, max b d, fun w => ?_⟩
    rw [Polynomial.eval_add, add_mul, Nat.cast_add]
    exact add_le_add
      ((hp w).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left a
        (Nat.pow_le_pow_right (Nat.succ_pos w) (le_max_left _ _)))))
      ((hq w).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_right (Nat.succ_pos w) (le_max_right _ _)))))
  | monomial n x =>
    obtain ⟨a,ha⟩ := exists_nat_gt x
    refine ⟨a,n,fun w => ?_⟩
    rw [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul ha.le (pow_le_pow_left₀ (Nat.cast_nonneg w)
      (Nat.cast_le.mpr (Nat.le_succ _)) _) (by positivity) (Nat.cast_nonneg _)

/-- Every real polynomial fails on arbitrarily large positive widths, even if
the order, coefficients and starting index are chosen anew at each width. -/
theorem beyond_polynomial {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (P : Polynomial ℝ) (W : ℕ) :
    ∃ w : ℕ, W < w ∧ ∀ r N : ℕ, ∀ c : ℕ → ℝ,
      Recurs (partition w (p/q : ℝ)) r N c → P.eval (w : ℝ) < (r : ℝ) := by
  obtain ⟨C,D,hP⟩ := polynomial_majorant P
  let k := 2*(C+D+1)+W
  have hw : k+1 < 3^(k+1) := Nat.lt_pow_self (by decide)
  refine ⟨3^(k+1)-1, by unfold k at *; omega, ?_⟩
  intro r N c h
  apply (hP _).trans_lt
  rw [Nat.sub_add_cancel (show 1 ≤ 3^(k+1) by omega)]
  exact Nat.cast_lt.mpr (odd_ratio_superpolynomial hp hq C D k (by unfold k; omega) r N c h)

theorem unit_beyond_polynomial (P : Polynomial ℝ) (W : ℕ) :
    ∃ w : ℕ, W < w ∧ ∀ r N : ℕ, ∀ c : ℕ → ℝ,
      Recurs (partition w 1) r N c → P.eval (w : ℝ) < (r : ℝ) := by
  simpa using beyond_polynomial (p := 1) (q := 1) (by decide) (by decide) P W

/-- Real dimension of the subspace reached from the empty boundary.
For positive activities this equals the least eventual scalar order. -/
def recurrenceOrder (w : ℕ) (a : ℝ) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (walk w a)))

/-- A first dependence among the boundary vectors already gives a recurrence
starting at length zero. This direction needs no positivity. -/
theorem exists_order_le (w : ℕ) (a : ℝ) :
    ∃ r ≤ recurrenceOrder w a, ∃ c, Recurs (partition w a) r 0 c := by
  let U (r : ℕ) := Submodule.span ℝ (walk w a '' (↑(range r) : Set ℕ))
  have dep : ∃ r ≤ recurrenceOrder w a, walk w a r ∈ U r := by
    by_contra! hn
    have grows (r : ℕ) (hr : r ≤ recurrenceOrder w a) : U r < U (r+1) := by
      refine lt_iff_le_not_ge.mpr ⟨Submodule.span_mono (Set.image_mono ?_), ?_⟩
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))
      · intro h
        exact hn r hr (h (Submodule.subset_span ⟨r, mem_range.mpr (Nat.lt_succ_self _), rfl⟩))
    have lo (j : ℕ) (hj : j ≤ recurrenceOrder w a + 1) : j ≤ Module.finrank ℝ (U j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt (grows j (by omega))))
    have hi (j : ℕ) : Module.finrank ℝ (U j) ≤ recurrenceOrder w a :=
      Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
    exact (Nat.not_succ_le_self _) ((lo _ le_rfl).trans (hi _))
  obtain ⟨r,hr,hm⟩ := dep
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm
  refine ⟨r,hr,c,?_⟩
  rw [partition_eq]
  have hd : defect w a r c 0 = 0 := by
    funext A
    simpa [defect] using sub_eq_zero.mpr (congrFun hc.symm A)
  intro n _
  have he := pair_defect (w := w) (a := a) r 0 c (walk w a n)
  rw [hd, show pair (0 : Mask w → ℝ) (walk w a n) = 0 by simp [pair]] at he
  simpa only [gram, zero_add, Nat.add_comm _ n] using sub_eq_zero.mp he.symm

/-- For every positive activity, the minimum is attained without any delay. -/
theorem order_attained (w : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c, Recurs (partition w a) (recurrenceOrder w a) 0 c := by
  obtain ⟨r,hr,c,h⟩ := exists_order_le w a
  exact ⟨c, le_antisymm hr (rank_le ha h) ▸ h⟩

theorem least_order (w : ℕ) (a : ℝ) (ha : 0 < a) :
    IsLeast {r | ∃ N c, Recurs (partition w a) r N c} (recurrenceOrder w a) := by
  refine ⟨⟨0, order_attained w a ha⟩, ?_⟩
  rintro r ⟨N,c,h⟩
  exact rank_le ha h

/-- Theorem 1 in its original indexing, stated for the actual minimum. -/
theorem manuscript {p q : ℕ} (hp : Odd p) (hq : Odd q) {k : ℕ} (hk : 1 ≤ k) :
    2^k * 3^(k*(k-1)/2) ≤ 2 * (∏ i ∈ Ico 1 k, (2*3^i+1)) ∧
    2 * (∏ i ∈ Ico 1 k, (2*3^i+1)) ≤ recurrenceOrder (3^k-1) (p/q : ℝ) := by
  have hp' : 0 < p := by obtain ⟨j,hj⟩ := hp; omega
  have hq' : 0 < q := by obtain ⟨j,hj⟩ := hq; omega
  obtain ⟨c,h⟩ := order_attained (3^k-1) (p/q : ℝ) (by positivity)
  cases k with
  | zero => omega
  | succ k =>
    rw [prod_Ico_eq_prod_range]
    simpa [Nat.add_comm 1] using fixed_activity hp hq k _ 0 c h

theorem minimum_beyond_polynomial {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (P : Polynomial ℝ) (W : ℕ) :
    ∃ w : ℕ, W < w ∧ P.eval (w : ℝ) < (recurrenceOrder w (p/q : ℝ) : ℝ) := by
  obtain ⟨w,hw,h⟩ := beyond_polynomial hp hq P W
  have hp' : 0 < p := by obtain ⟨j,hj⟩ := hp; omega
  have hq' : 0 < q := by obtain ⟨j,hj⟩ := hq; omega
  obtain ⟨c,hc⟩ := order_attained w (p/q : ℝ) (by positivity)
  exact ⟨w,hw,h _ _ _ hc⟩

/-- Every real polynomial is beaten at every sufficiently late power-of-three
width in the manuscript, with the same threshold for all odd ratios. -/
theorem eventual_minimum (P : Polynomial ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ p q : ℕ, Odd p → Odd q →
      P.eval ((3^k-1 : ℕ) : ℝ) < (recurrenceOrder (3^k-1) (p/q : ℝ) : ℝ) := by
  obtain ⟨C,D,hP⟩ := polynomial_majorant P
  refine ⟨2*(C+D+1)+1, ?_⟩
  rintro (_|k) hk p q hp hq
  · omega
  have hp' : 0 < p := by obtain ⟨j,hj⟩ := hp; omega
  have hq' : 0 < q := by obtain ⟨j,hj⟩ := hq; omega
  obtain ⟨c,h⟩ := order_attained (3^(k+1)-1) (p/q : ℝ) (by positivity)
  apply (hP _).trans_lt
  rw [Nat.sub_add_cancel (show 1 ≤ 3^(k+1) from Nat.succ_le_of_lt (by positivity))]
  exact Nat.cast_lt.mpr (odd_ratio_superpolynomial hp hq C D k (by omega) _ _ _ h)

theorem unit_minimum (P : Polynomial ℝ) :
    ∃ K : ℕ, ∀ k ≥ K,
      P.eval ((3^k-1 : ℕ) : ℝ) < (recurrenceOrder (3^k-1) 1 : ℝ) := by
  obtain ⟨K,h⟩ := eventual_minimum P
  exact ⟨K, fun k hk => by simpa using h k hk 1 1 (by decide) (by decide)⟩

end DimerStrip
