import DimerBounds.Support
import Mathlib.Algebra.Field.Subfield.Basic

/-! A separate conjugation in each coordinate distinguishes all ternary products. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip
variable {m : ℕ}

/-- Each coordinate can be inverted by a real embedding of a single subfield,
while the other coordinates stay fixed. -/
def SeparateInversions (x : Fin m → ℝ) : Prop :=
  ∃ (K : Subfield ℝ) (y : Fin m → K), (∀ j, (y j : ℝ) = x j) ∧
    ∀ i, ∃ f : K →+* ℝ, f (y i) = (x i)⁻¹ ∧ ∀ j, j ≠ i → f (y j) = x j

lemma pick_pos {a : ℝ} (ha : 1 < a) (j : Fin 3) : 0 < pick a j := by
  have hp := zero_lt_one.trans ha
  unfold pick
  split_ifs <;> positivity

lemma pick_injective {a : ℝ} (ha : 1 < a) : Function.Injective (pick a) := by
  have hl := inv_lt_one_of_one_lt₀ ha
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pick] <;> linarith

lemma conjugate_base {K : Subfield ℝ} {y : Fin m → K}
    (x : Fin m → ℝ) (i : Fin m) (f : K →+* ℝ)
    (hfi : f (y i) = (x i)⁻¹) (hfj : ∀ j, j ≠ i → f (y j) = x j)
    (d : Fin m → Fin 3) (hx : ∀ j, 1 < x j) :
    f (∏ j, pick (y j) (d j)) * (pick (x i) (d i))^2 = base x d := by
  have special : f (pick (y i) (d i)) = (pick (x i) (d i))⁻¹ := by
    unfold pick
    split_ifs <;> simp [hfi]
  rw [base, ← mul_prod_erase _ _ (mem_univ i), map_mul, special,
    ← mul_prod_erase _ (fun j => pick (x j) (d j)) (mem_univ i), map_prod]
  have rest : (∏ j ∈ univ.erase i, f (pick (y j) (d j))) =
      ∏ j ∈ univ.erase i, pick (x j) (d j) := by
    apply prod_congr rfl
    intro j hj
    have e := hfj j (mem_erase.mp hj).1
    unfold pick
    split_ifs <;> simp [e]
  rw [rest, pow_two]
  have hn := (pick_pos (hx i) (d i)).ne'
  field_simp

theorem base_injective (x : Fin m → ℝ) (hx : ∀ i, 1 < x i)
    (h : SeparateInversions x) : Function.Injective (base x) := by
  obtain ⟨K,y,hy,hs⟩ := h
  intro d e he
  have lift : (∏ j, pick (y j) (d j)) = ∏ j, pick (y j) (e j) := by
    apply Subtype.ext
    have co (t : Fin m → Fin 3) : ((∏ j, pick (y j) (t j) : K) : ℝ) = base x t := by
      change K.subtype _ = _
      rw [map_prod, base]
      apply prod_congr rfl
      intro j _
      have hj : K.subtype (y j) = x j := hy j
      unfold pick
      split_ifs <;> simp only [map_one, map_inv₀, hj]
    exact (co d).trans (he.trans (co e).symm)
  funext i
  obtain ⟨f, hfi, hfj⟩ := hs i
  have hd := conjugate_base x i f hfi hfj d hx
  have hb := conjugate_base x i f hfi hfj e hx
  rw [lift, he] at hd
  have hp : 0 < base x e := prod_pos fun j _ => pick_pos (hx j) _
  have hn : f (∏ j, pick (y j) (e j)) ≠ 0 := by
    intro h0
    exact hp.ne' (by rw [← hb, h0, zero_mul])
  have eq := (mul_right_inj' hn).mp (hd.trans hb.symm)
  apply pick_injective (hx i)
  nlinarith [pick_pos (hx i) (d i), pick_pos (hx i) (e i)]

theorem exponential_support (x : Fin m → ℝ) (hx : ∀ i, 1 < x i)
    (h : SeparateInversions x) : (univ.image (base x)).card = 3^m := by
  rw [card_image_of_injective _ (base_injective x hx h), card_univ, Fintype.card_fun]
  simp

end DimerStrip
