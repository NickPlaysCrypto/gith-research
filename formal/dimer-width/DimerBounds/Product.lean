import DimerBounds.Conjugates

/-! From the even-length planar product to a positive moment expansion. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
variable {m : ℕ}

def factor (u : ℝ) (n : ℕ) : ℝ :=
  (u^(2*n+1) + (u⁻¹)^(2*n+1)) / (u + u⁻¹)

def mass (u : ℝ) (d : Fin 3) : ℝ :=
  (if d = 0 then 2 else if d = 1 then u^2 else (u⁻¹)^2) / (u + u⁻¹)^2

def fourth (u : Fin m → ℝ) (i : Fin m) : ℝ := (u i)^4

lemma mass_pos {u : ℝ} (hu : 1 < u) (d : Fin 3) : 0 < mass u d := by
  have := zero_lt_one.trans hu
  unfold mass
  split_ifs <;> positivity

lemma factor_expand {u : ℝ} (hu : 1 < u) (n : ℕ) :
    (factor u n)^2 = ∑ d : Fin 3, mass u d * (pick (u^4) d)^n := by
  have h0 := (zero_lt_one.trans hu).ne'
  have hmul : u^(2*n+1) * (u⁻¹)^(2*n+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  rw [factor, div_pow, add_sq, mul_assoc 2, hmul, Fin.sum_univ_three]
  norm_num [mass, pick, ← inv_pow, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide]
  ring

theorem product_expand (u : Fin m → ℝ) (hu : ∀ i, 1 < u i) (n : ℕ) :
    (∏ i, factor (u i) n)^2 =
      ∑ d : Fin m → Fin 3, (∏ i, mass (u i) (d i)) * (base (fourth u) d)^n := by
  rw [← prod_pow]
  conv_lhs =>
    arg 2
    ext i
    rw [factor_expand (hu i)]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun d _ => by rw [prod_mul_distrib, prod_pow]; rfl

theorem generic_of_product {w s : ℕ} (u : Fin m → ℝ) (hu : ∀ i, 1 < u i)
    (h : ∀ n, partition w 0 (2*n) = (∏ i, factor (u i) n)^2)
    (hc : s ≤ (univ.image (base (fourth u))).card) : GenericBound w s := by
  apply generic_of_minor (b := 0)
  exact positive_mixture_minor (fun n => (h n).trans (product_expand u hu n))
    (fun d => prod_pos fun i _ => mass_pos (hu i) (d i)) hc

lemma fourth_gt (u : Fin m → ℝ) (hu : ∀ i, 1 < u i) (i : Fin m) :
    1 < fourth u i := one_lt_pow₀ (hu i) (by decide : 4 ≠ 0)

theorem quadratic_of_product {w : ℕ} (u : Fin m → ℝ) (hu : ∀ i, 1 < u i)
    (hinj : Function.Injective u)
    (h : ∀ n, partition w 0 (2*n) = (∏ i, factor (u i) n)^2) :
    GenericBound w (m*(m+1)+1) := by
  apply generic_of_product u hu h
  apply quadratic_support _ (fourth_gt u hu)
  intro i j e
  apply hinj
  rcases lt_trichotomy (u i) (u j) with hl | hl | hl
  · exact False.elim ((pow_lt_pow_left₀ hl (zero_lt_one.trans (hu i)).le
      (by decide : 4 ≠ 0)).ne e)
  · exact hl
  · exact False.elim ((pow_lt_pow_left₀ hl (zero_lt_one.trans (hu j)).le
      (by decide : 4 ≠ 0)).ne e.symm)

theorem exponential_of_product {w : ℕ} (u : Fin m → ℝ) (hu : ∀ i, 1 < u i)
    (hflip : SeparateInversions (fourth u))
    (h : ∀ n, partition w 0 (2*n) = (∏ i, factor (u i) n)^2) :
    GenericBound w (3^m) :=
  generic_of_product u hu h (exponential_support _ (fourth_gt u hu) hflip).ge

end DimerStrip
