import Mathlib

/-! Reusable reductions distilled from Left to Solve. See README for the
corresponding credited constructions. This file is independent of those files. -/
namespace LTS.Methods
open Finset

/-! 1. Compare the two crossings without estimating either norm exactly. -/

theorem ratio_gap {a b : ℝ} {mass degree : ℕ}
    (large : (mass : ℝ) ≤ a) (small : b^2 ≤ degree) (positive : 0 < b) :
    (mass : ℝ) / Real.sqrt degree ≤ a / b := by
  have h := Real.le_sqrt_of_sq_le small
  exact div_le_div₀ (le_trans (by positivity) large) large positive h

/-! 2. Any strict ranking into few bins produces a large antichain. -/

theorem large_layer {α : Type*} [Fintype α] [PartialOrder α] {bins k : ℕ}
    (rank : α → Fin bins) (inc : StrictMono rank) (h : 0 < bins)
    (size : bins * k ≤ Fintype.card α) :
    ∃ s : Finset α, k ≤ s.card ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ a ≤ b := by
  classical
  have : Nonempty (Fin bins) := ⟨⟨0,h⟩⟩
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card rank
    (n:=k) (by simpa using size)
  refine ⟨univ.filter (fun a => rank a = z), hz, ?_⟩
  intro a ha b hb ne le
  exact (inc (lt_of_le_of_ne le ne)).ne
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-! 3. Perturb the spacing, then solve unit triangular rows over the integers. -/

/-- A perturbation of diameter less than K preserves different integer levels.
Requiring equal offsets on ties preserves the full ordering. -/
theorem preserve_levels {α : Type*} (base err : α → ℤ) (K : ℤ)
    (gap : ∀ x y, err x - err y < K)
    (ties : ∀ x y, base x = base y → err x = err y) (x y : α) :
    K * base x + err x ≤ K * base y + err y ↔ base x ≤ base y := by
  have hp : 0 < K := by simpa using gap x x
  have strict (a b : α) (h : base a < base b) :
      K * base a + err a < K * base b + err b := by
    have u := mul_le_mul_of_nonneg_left (show base a + 1 ≤ base b by omega) hp.le
    linarith [gap a b]
  constructor
  · exact fun h => le_of_not_gt fun g => (strict y x g).not_ge h
  · intro h
    rcases h.eq_or_lt with e|lt
    · rw [e, ties x y e]
    · exact (strict x y lt).le

/-- Row i reads variables 0 through i. Its last coefficient is one. -/
theorem cancel_rows (A : ℕ → ℕ → ℤ) (diag : ∀ i, A i i = 1)
    (target : ℕ → ℤ) (n : ℕ) :
    ∃ u : ℕ → ℤ, ∀ i < n, ∑ j ∈ range (i+1), A i j * u j = target i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    let z := target n - ∑ j ∈ range n, A n j * v j
    let u := Function.update v n z
    have same (i : ℕ) (hi : i ≤ n) (r : ℕ) :
        ∑ j ∈ range i, A r j * u j = ∑ j ∈ range i, A r j * v j := by
      refine sum_congr rfl ?_
      intro j hj
      have ne : j ≠ n := ((mem_range.mp hj).trans_le hi).ne
      simp [u, ne]
    refine ⟨u, fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      rw [sum_range_succ, same n le_rfl, diag, one_mul]
      simp [u, z]
    · rw [same (i+1) (by omega), hv i (by omega)]

/-! 4. One forbidden slot absorbs one exceptional partner. -/

theorem redirect {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (inj : Set.InjOn f (s : Set α)) (extra spare : β)
    (available : spare ∈ t) (unused : ∀ x ∈ s, f x ≠ spare)
    (allowed : ∀ x ∈ s, f x ∈ t ∨ f x = extra) : s.card ≤ t.card := by
  let g := fun x => if f x = extra then spare else f x
  apply card_le_card_of_injOn g
  · intro x hx
    change g x ∈ t
    by_cases e : f x = extra
    · simpa only [g, e, if_true] using available
    · simpa only [g, e, if_false] using (allowed x hx).resolve_right e
  · intro a ha b hb e
    apply inj ha hb
    have u := unused a ha
    have v := unused b hb
    dsimp only [g] at e
    split_ifs at e <;> grind

/-! 5. The union and drift theorems are in Period.lean. -/

/-! 6. A pair of opposite moves can never jump over an integer. -/

theorem coupled_window (up down : ℕ → ℤ) (m y : ℤ) (d : ℕ)
    (rise : ∀ j < d, up (j+1) - up j ≤ m+1)
    (fall : ∀ j < d, m ≤ down j - down (j+1))
    (start : up 0 + down 0 ≤ y) (stop : y ≤ up d + down d) :
    ∃ j ≤ d, up j + down j = y := by
  induction d with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ d ih =>
    by_cases h : y ≤ up d + down d
    · obtain ⟨j,hj,hj'⟩ := ih (fun j a => rise j (by omega)) (fun j a => fall j (by omega)) h
      exact ⟨j,by omega,hj'⟩
    · have := rise d (by omega)
      have := fall d (by omega)
      exact ⟨_, le_rfl, by omega⟩

/-! 7. Abstract interpretation of a reflected unknown pair. -/

def reflected {α : Type*} [DecidableEq α] (f : Bool → Bool → α) : Option α :=
  if f false false = f true true then some (f true true) else none

theorem reflected_iff {α : Type*} [DecidableEq α] (f : Bool → Bool → α) (a : α) :
    reflected f = some a ↔ ∀ x y, x = y → f x y = a := by
  simp only [reflected, Bool.forall_bool]
  split <;> simp_all
  grind

/-- With the other three cells on, equality of the vertical neighbors
certifies a live cell. Independent unknowns would allow a dead one. -/
theorem rule873_strict :
    let f := fun x y : Bool => (873 : ℕ).testBit (1 + 2*(2+x.toNat+y.toNat))
    reflected f = some true ∧ f false true = false := by decide

/-! 8. Conjugate a degree multiplier by any separating family of linear probes.
The two original recurrences correspond to polynomials X² and X²+X. -/

section Transfer
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (read : ℕ → V →ₗ[ℚ] ℚ) (T : V → V)

theorem read_power (scale : ∀ n v, read n (T v) = n * read n v)
    (k n : ℕ) (v : V) : read n (T^[k] v) = (n : ℚ)^k * read n v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', scale, ih, pow_succ]; ring

theorem transfer (sep : ∀ u v, (∀ n, read n u = read n v) → u = v)
    (scale : ∀ n v, read n (T v) = n * read n v)
    (s : Finset ℕ) (c : ℕ → ℚ) (f df g : V)
    (product : ∀ n, n * read n f = read n df +
      (∑ k ∈ s, c k * (n : ℚ)^k) * read n g) :
    T f = df + ∑ k ∈ s, c k • (T^[k] g) := by
  apply sep
  intro n
  rw [scale, product, sum_mul, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, read_power read T scale, mul_assoc]
end Transfer

/-! 9. Eliminate two auxiliary counts at a zero of the kernel determinant. -/

theorem kernel_eliminate {R : Type*} [CommRing R] [IsDomain R]
    {a b c d l u p q r s f trial : R}
    (row₁ : a*l + b*u + p*f = r) (row₂ : c*l + d*u + q*f = s)
    (root : a*d - b*c = 0) (nz : d*p - b*q ≠ 0)
    (test : (d*p - b*q)*trial = d*r - b*s) : f = trial := by
  apply mul_left_cancel₀ nz
  rw [test]
  linear_combination d*row₁ - b*row₂ - l*root

/-! 10. Generalization of @MrSeizy's prime-power budget to k+1 = p^c. -/

theorem divisor_budget {p m e k b c : ℕ} (hp : p.Prime) (hm : Squarefree m)
    (hc : p.Coprime m) (hk : k ≠ 0) (hk' : k + 1 = p ^ c) (he : e + 1 = p ^ b)
    (hb : b + c * m.primeFactors.card ≤ e) :
    (p ^ e * m ^ k).divisors.card ∣ p ^ e * m ^ k := by
  have htau : (m ^ k).divisors.card = (k + 1) ^ m.primeFactors.card := by
    rw [Nat.card_divisors (pow_ne_zero _ hm.ne_zero), Nat.primeFactors_pow m hk, ← prod_const]
    exact prod_congr rfl fun q hq => by
      simp [Nat.factorization_pow, Nat.factorization_eq_one_of_squarefree hm
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)]
  rw [((hc.pow_left e).pow_right k).card_divisors_mul, Nat.divisors_prime_pow hp, card_map,
    card_range, htau, hk', he, ← pow_mul, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p hb) _

/-! 11. Two different engines for permanent congruences. -/

theorem inverse_moment {α R : Type*} [Fintype α] [CommSemiring R]
    (e : α ≃ α) (weight : α → R) :
    ∑ x, weight x * weight (e x) = ∑ y, weight y * weight (e.symm y) := by
  exact Fintype.sum_equiv e _ _ fun x => by simp [mul_comm]

/-- The sum of pair products, recording each pair once in list order. -/
def pairs {R : Type*} [CommRing R] : List R → R
  | [] => 0
  | a::xs => a * xs.sum + pairs xs

/-- All terms of degree three and higher vanish. In ZMod 8 take d = 2. -/
theorem truncate {R : Type*} [CommRing R] (d : R) (nilpotent : d^3 = 0) (xs : List R) :
    (xs.map fun a => 1+d*a).prod = 1+d*xs.sum + d^2*pairs xs := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, ih, pairs, List.sum_cons]
    linear_combination (a * pairs xs) * nilpotent

/-! 12. One aggregate tail bound suffices, irrespective of the later signs. -/

theorem leading_negative {α : Type*} [DecidableEq α] (s : Finset α)
    (v : α → ℝ) (a : α) (ha : a ∈ s) (budget : ℝ)
    (lead : v a < -budget) (tail : ∑ i ∈ s.erase a, |v i| ≤ budget) :
    ∑ i ∈ s, v i < 0 := by
  rw [← add_sum_erase s v ha]
  have h := (le_abs_self _).trans ((abs_sum_le_sum_abs v (s.erase a)).trans tail)
  linarith

/-! 13. Two-step return maps repeatedly square the small residual parameter. -/

def doubleAngle (q : ℤ) : ℤ := 2*q^2-1

theorem return_invariant (t : ℝ) (q : ℤ) (small : 0 < t ∧ t < 1/16)
    (eqn : 2*(q : ℝ)*t = 1+t^2) (n : ℕ) :
    let u := t^(2^n)
    0 < u ∧ u < 1/16 ∧ 2*((doubleAngle^[n] q : ℤ) : ℝ)*u = 1+u^2 := by
  induction n with
  | zero => simpa using And.intro small.1 (And.intro small.2 eqn)
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pow_succ, pow_mul, Function.iterate_succ_apply']
    obtain ⟨a,b,e⟩ := ih
    refine ⟨by positivity, by nlinarith, ?_⟩
    rw [show ∀ r, doubleAngle r = 2*r^2-1 from fun _ => rfl]
    push_cast
    linear_combination (2*(doubleAngle^[n] q : ℤ)*t^(2^n)+1+(t^(2^n))^2)*e

/-! 14. The odd-trace obstruction lives in Trace.lean. -/

/-! 15. The rank bound is necessary for any number of independent colors.
The two-color converse and complementary minors are in Matroid.lean. -/
open Module Submodule

theorem color_capacity {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (v : ι → V) (color : ι → Fin k)
    (ind : ∀ b, LinearIndependent K (fun i : {i // color i = b} => v i))
    (J : Finset ι) : J.card ≤ k * finrank K (span K (v '' (J : Set ι))) := by
  classical
  rw [mul_comm k, ← Fintype.card_fin k, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f:=color) (fun _ _ => mem_univ _) _ ?_
  intro b _
  let S := J.filter (fun i => color i = b)
  let e : S → {i // color i = b} := fun i => ⟨i.val, (mem_filter.mp i.property).2⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun i : {i // color i = b} => i.val) h)
  have li : LinearIndependent K (fun i : S => v i) := (ind b).comp e inj
  have eq : finrank K (span K (v '' (S : Set ι))) = S.card := by
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card li).trans (Fintype.card_coe S)
  change S.card ≤ _
  rw [← eq]
  exact Submodule.finrank_mono (span_mono (Set.image_mono
    (show (S : Set ι) ⊆ (J : Set ι) from fun _ h => (mem_filter.mp h).1)))

/-! 16. Perturb an optimizer in the convex hull of any set of generators. -/

theorem feasible_direction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (vertices : Set V) (p v : V) (t : ℝ)
    (optimal : ∀ x ∈ vertices, f x ≤ f p) (ht : 0 < t)
    (feasible : p - t • v ∈ convexHull ℝ vertices) : 0 ≤ f v := by
  have le : f (p - t • v) ≤ f p :=
    convexHull_min (t := {x | f x ≤ f p}) (fun x hx => optimal x hx)
      (convex_halfSpace_le ⟨map_add f, map_smul f⟩ _) feasible
  rw [map_sub, map_smul, smul_eq_mul] at le
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * f v) ht

end LTS.Methods
