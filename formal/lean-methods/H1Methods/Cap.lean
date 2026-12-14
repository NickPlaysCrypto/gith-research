import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Dimension-independent occupancy in a recentered spherical cap.
Inspired by Levent Alpöge, arXiv:1804.05859, §5.3, Lemma 47
(https://arxiv.org/pdf/1804.05859). We keep the differences unnormalized.
The inputs are angular separation and cap estimates. The final averaging
step assumes bounds for the number of caps and the available moment.
-/

namespace H1Methods.Cap

open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum the full Gram matrix. The off-diagonal loss is quadratic in the
number of vectors while the diagonal contribution is linear. -/
theorem negative_sum {s : Finset ι} (u : ι → E) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : 0 < δ) (hn : ∀ i ∈ s, ‖u i‖ ^ 2 ≤ R)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫ ≤ -δ) :
    δ * s.card ≤ R + δ := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs, add_nonneg hR hδ.le]
  have hrow : ∀ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫ ≤ R + δ - s.card * δ := by
    intro i hi
    calc
      _ ≤ ∑ j ∈ s, ((if i = j then R + δ else 0) - δ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        split
        next h =>
          subst j
          rw [real_inner_self_eq_norm_sq, add_sub_cancel_right]
          exact hn i hi
        next h => simpa using hp i hi j hj h
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi, Finset.sum_const, nsmul_eq_mul]
  have h : 0 ≤ ⟪∑ i ∈ s, u i, ∑ j ∈ s, u j⟫ := real_inner_self_nonneg
  rw [sum_inner] at h
  simp_rw [inner_sum] at h
  have hsum := h.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [mul_comm]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsum hpos)

/-- Recenter the cap. A strict gap between 2a and 1+b gives the
negative off-diagonal margin. -/
theorem centered_pair {x y z : E} (hz : ‖z‖ = 1) {a b : ℝ}
    (hx : a ≤ ⟪x, z⟫) (hy : a ≤ ⟪y, z⟫) (hxy : ⟪x, y⟫ ≤ b) :
    ⟪x - z, y - z⟫ ≤ -(2 * a - 1 - b) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y z,
    real_inner_self_eq_norm_sq, hz]
  linarith

/-- A rank-free cap bound, valid even if a point equals the center. -/
theorem occupancy {s : Finset ι} (v : ι → E) {z : E} (hz : ‖z‖ = 1)
    {a b : ℝ} (ha : a ≤ 1) (hgap : 0 < 2 * a - 1 - b)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) (hc : ∀ i ∈ s, a ≤ ⟪v i, z⟫)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ b) :
    (2 * a - 1 - b) * s.card ≤ 1 - b := by
  have hnorm : ∀ i ∈ s, ‖v i - z‖ ^ 2 ≤ 2 - 2 * a := by
    intro i hi
    rw [norm_sub_sq_real, hn i hi, hz]
    linarith [hc i hi]
  refine le_trans (negative_sum (fun i ↦ v i - z) (by linarith : 0 ≤ 2 - 2 * a)
    hgap hnorm (fun i hi j hj h ↦ centered_pair hz (hc i hi) (hc j hj) (hp i hi j hj h))) ?_
  linarith

/-- A stronger variant moves the center to `a • z`. This improves the
margin by `(1-a)^2` for nonnegative cap thresholds. -/
theorem scaled_occupancy {s : Finset ι} (v : ι → E) {z : E} (hz : ‖z‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hgap : 0 < a ^ 2 - b)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) (hc : ∀ i ∈ s, a ≤ ⟪v i, z⟫)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ b) :
    (a ^ 2 - b) * s.card ≤ 1 - b := by
  have h : ∀ i ∈ s, a ^ 2 ≤ a * ⟪v i, z⟫ :=
    fun i hi ↦ (sq a).le.trans (mul_le_mul_of_nonneg_left (hc i hi) ha)
  have hnorm : ∀ i ∈ s, ‖v i - a • z‖ ^ 2 ≤ 1 - a ^ 2 := by
    intro i hi
    rw [norm_sub_sq_real, hn i hi, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, hz]
    linarith [h i hi]
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ⟪v i - a • z, v j - a • z⟫ ≤ -(a ^ 2 - b) := by
    intro i hi j hj hij
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (v j) z,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, hz]
    linarith [h i hi, h j hj, hp i hi j hj hij]
  have hR : 0 ≤ 1 - a ^ 2 := by nlinarith
  exact (negative_sum (fun i ↦ v i - a • z) hR hgap hnorm hpair).trans_eq (by ring)

/-- Angular separation gives the metric separation used to discard
short differences. The angular bound here may be weaker than the one
available for the remaining points. -/
theorem separated {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {ρ c : ℝ}
    (hxy : ⟪x, y⟫ ≤ c) (hρ : (2 * ρ) ^ 2 ≤ 2 - 2 * c) :
    2 * ρ ≤ ‖x - y‖ := by
  have h : (2 * ρ) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, hx, hy]
    linarith
  nlinarith [norm_nonneg (x - y)]

omit [InnerProductSpace ℝ E] in
/-- There is at most one difference too short to use. -/
theorem short_count {s : Finset ι} (v : ι → E) (z : E) {ρ : ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ ≤ ‖v i - v j‖) :
    (s.filter fun i ↦ ‖v i - z‖ < ρ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  obtain ⟨his, hiρ⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hjρ⟩ := Finset.mem_filter.mp hj
  by_contra h
  have ht := norm_sub_le (v i - z) (v j - z)
  rw [sub_sub_sub_cancel_right] at ht
  linarith [hsep i his j hjs h]

/-- Only the retained points need the strong inner product bound. -/
theorem occupancy_with_exception {s : Finset ι} (v : ι → E) {z : E} (hz : ‖z‖ = 1)
    {a b ρ : ℝ} (ha : a ≤ 1) (hgap : 0 < 2 * a - 1 - b)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) (hc : ∀ i ∈ s, a ≤ ⟪v i, z⟫)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ ≤ ‖v i - v j‖)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ ≤ ‖v i - z‖ → ρ ≤ ‖v j - z‖ → ⟪v i, v j⟫ ≤ b) :
    (2 * a - 1 - b) * s.card ≤ 1 - b + (2 * a - 1 - b) := by
  let P := fun i ↦ ‖v i - z‖ < ρ
  have hrest := occupancy (s := s.filter fun i ↦ ¬P i) v hz ha hgap
    (fun i hi ↦ hn i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ hc i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj h ↦ hp i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h
      (le_of_not_gt (Finset.mem_filter.mp hi).2) (le_of_not_gt (Finset.mem_filter.mp hj).2))
  have hshort : ((s.filter P).card : ℝ) ≤ 1 := by exact_mod_cast short_count v z hsep
  rw [← Finset.card_filter_add_card_filter_not P, Nat.cast_add, mul_add, add_comm]
  exact add_le_add hrest ((mul_le_mul_of_nonneg_left hshort hgap.le).trans_eq (mul_one _))

/-- Add the cap bounds. Overlap is harmless, and the cap indices can
include a height range. -/
theorem cover_count {κ : Type*} {s : Finset ι} {t : Finset κ}
    (caps : κ → Finset ι) (hcover : ∀ i ∈ s, ∃ j ∈ t, i ∈ caps j)
    {δ K : ℝ} (hδ : 0 ≤ δ) (hcap : ∀ j ∈ t, δ * (caps j).card ≤ K) :
    δ * s.card ≤ K * t.card := by
  classical
  have hs : s ⊆ t.biUnion caps := fun i hi ↦ Finset.mem_biUnion.mpr (hcover i hi)
  have h : (s.card : ℝ) ≤ ∑ j ∈ t, ((caps j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_left h hδ).trans ?_
  rw [Finset.mul_sum]
  simpa only [nsmul_eq_mul, mul_comm K] using
    Finset.sum_le_card_nsmul t (fun j ↦ δ * ((caps j).card : ℝ)) K hcap

/-- Compare the packing base with the available moment. For a Selmer
application take `B = 2`, and bound `2 ^ rank` by the Selmer size. No
finite mean bound is inferred from an asymptotic mean. -/
theorem average_from_cover {α κ : Type*} (family : Finset α)
    (points : α → Finset ι) (indices : α → Finset κ) (caps : α → κ → Finset ι)
    (r : α → ℕ) (moment : α → ℝ) {δ K A q B M : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hq : 0 ≤ q) (hbase : q ≤ B)
    (hcover : ∀ x ∈ family, ∀ i ∈ points x, ∃ j ∈ indices x, i ∈ caps x j)
    (hcap : ∀ x ∈ family, ∀ j ∈ indices x, δ * (caps x j).card ≤ K)
    (hpack : ∀ x ∈ family, ((indices x).card : ℝ) ≤ A * q ^ r x)
    (hr : ∀ x ∈ family, B ^ r x ≤ moment x)
    (hmean : ∑ x ∈ family, moment x ≤ M * family.card) :
    δ * (∑ x ∈ family, ((points x).card : ℝ)) ≤ K * A * (M * family.card) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean (mul_nonneg hK hA))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have he := (pow_le_pow_left₀ hq hbase (r x)).trans (hr x hx)
  rw [mul_assoc]
  exact (cover_count (caps x) (hcover x hx) hδ (hcap x hx)).trans
    (mul_le_mul_of_nonneg_left ((hpack x hx).trans (mul_le_mul_of_nonneg_left he hA)) hK)

end H1Methods.Cap
