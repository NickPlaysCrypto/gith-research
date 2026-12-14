import DimerTransfer.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Natural logarithms per vertex. The volume is (2n)^3. -/
noncomputable section
open Real Filter
open scoped Topology
namespace DimerTransfer

def loss : ℝ := 6 * log 2 + (13 / 2) * log 4

lemma log_lower_ratio {x y z : ℝ} {n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : (x / y)^n ≤ z) : (n : ℝ) * (log x - log y) ≤ log z := by
  have hl := Real.log_le_log (pow_pos (div_pos hx hy) n) h
  rwa [Real.log_pow, Real.log_div hx.ne' hy.ne'] at hl

theorem finite_bound {M Z₂ Z₄ R₆ R₈ : ℝ} {n : ℕ} (hn : 0 < n)
    (z₂ : 0 < Z₂) (r₆ : 0 < R₆)
    (cut₁ : (Z₄/Z₂)^n ≤ M) (cut₂ : (R₈/R₆)^n ≤ Z₄)
    (lo : p8^(2*n) ≤ R₈) (hi : R₆ ≤ 2^24 * q6^(2*n))
    (ringBound : Z₂ ≤ (4^13 * c13^(2*n))^(2*n)) :
    endpoint - loss / ((2*n : ℕ) : ℝ) ≤ log M / ((2*n : ℕ) : ℝ)^3 := by
  have r₈ := (pow_pos p_pos (2*n)).trans_le lo
  have z₄ := (pow_pos (div_pos r₈ r₆) n).trans_le cut₂
  have h₁ := log_lower_ratio z₄ z₂ cut₁
  have h₂ := log_lower_ratio r₈ r₆ cut₂
  have h₃ := Real.log_le_log (pow_pos p_pos _) lo
  have h₄ := Real.log_le_log r₆ hi
  have h₅ := Real.log_le_log z₂ ringBound
  rw [Real.log_pow] at h₃
  rw [Real.log_mul (by norm_num) (pow_pos q_pos _).ne', Real.log_pow, Real.log_pow] at h₄
  rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos c_pos _).ne',
      Real.log_pow, Real.log_pow] at h₅
  push_cast at h₃ h₄ h₅ ⊢
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₆ := mul_le_mul_of_nonneg_left (sub_le_sub h₃ h₄) hn'.le
  have h₇ := mul_le_mul_of_nonneg_left (sub_le_sub (h₆.trans h₂) h₅) hn'.le
  have h₈ := mul_le_mul_of_nonneg_left exact_log (show (0:ℝ) ≤ (2*(n:ℝ))^3 by positivity)
  rw [le_div_iff₀ (by positivity), sub_mul, pow_succ (2*(n:ℝ)) 2,
      mul_comm ((2*(n:ℝ))^2), ← mul_assoc (loss / _) _ _, div_mul_cancel₀ _ (by positivity)]
  unfold loss
  linarith only [h₇.trans h₁, h₈]

def halfSide (m : ℕ) : ℕ := 2^(m+4)

def side (m : ℕ) : ℕ := 2 * halfSide m

lemma side_power (m : ℕ) : side m = 2^(m+5) := by
  exact (pow_succ' (2:ℕ) (m+4)).symm

lemma side_infinite : Tendsto (fun m => (side m : ℝ)) atTop atTop := by
  simp only [side_power]
  refine tendsto_natCast_atTop_atTop.comp (f := fun m : ℕ => (2:ℕ)^(m+5)) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (tendsto_add_atTop_nat 5)

/-- Takes the existence and value of the entropy limit as input. -/
theorem pass_limit {M : ℕ → ℝ} {ell : ℝ}
    (hlim : Tendsto (fun m => log (M m) / (side m : ℝ)^3) atTop (𝓝 ell))
    (b : ∀ m, endpoint - loss / (side m : ℝ) ≤ log (M m) / (side m : ℝ)^3) :
    endpoint ≤ ell := by
  have ht : Tendsto (fun m => endpoint - loss / (side m : ℝ)) atTop (𝓝 endpoint) := by
    simpa using (tendsto_const_nhds (x := endpoint)).sub
      ((tendsto_const_nhds (x := loss)).div_atTop side_infinite)
  exact le_of_tendsto_of_tendsto ht hlim (Eventually.of_forall b)

end DimerTransfer
