import DimerTransfer.Core
import DimerParity
import Mathlib.Tactic.FieldSimp

/-! A relation in a shifted orbit is exactly a recurrence of its scalar
moments. Consequently any order bound forces strict growth of even ratios. -/
noncomputable section
open Finset
namespace DimerTransfer
open DimerStrip

variable {ι : Type*} [Fintype ι] {u : ℕ → ι → ℝ} {s : ℕ → ℝ}

def residual (u : ℕ → ι → ℝ) (j r : ℕ) (c : ℕ → ℝ) (a : ι) : ℝ :=
  u (j+r) a - ∑ i ∈ range r, c i * u (j+i) a

lemma expand_residual (u : ℕ → ι → ℝ) (j r : ℕ) (c : ℕ → ℝ) (v : ι → ℝ) :
    dot (residual u j r c) v =
    dot (u (j+r)) v - ∑ i ∈ range r, c i * dot (u (j+i)) v := by
  simp only [residual, dot, sub_mul, sum_sub_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := univ) (t := range r)]

lemma test_residual (g : gram u s) (j r k : ℕ) (c : ℕ → ℝ) :
    dot (residual u j r c) (u (j+k)) =
    s (2*j+k+r) - ∑ i ∈ range r, c i * s (2*j+k+i) := by
  rw [expand_residual]
  have h (i : ℕ) : dot (u (j+i)) (u (j+k)) = s (2*j+k+i) := by
    rw [g, show j+i+(j+k) = 2*j+k+i by omega]
  simp only [h]

theorem residual_iff (g : gram u s) (j r : ℕ) (c : ℕ → ℝ) :
    dot (residual u j r c) (residual u j r c) = 0 ↔ Recurs s r (2*j) c := by
  constructor
  · intro h n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    apply sub_eq_zero.mp
    rw [← test_residual g]
    simp [dot, dot_zero _ h]
  · intro h
    have hz (k : ℕ) : dot (u (j+k)) (residual u j r c) = 0 := by
      rw [show dot (u (j+k)) (residual u j r c) = dot (residual u j r c) (u (j+k)) by
            exact sum_congr rfl fun _ _ => mul_comm _ _,
          test_residual g, h (2*j+k) (by omega), sub_self]
    rw [expand_residual]
    simp [hz]

theorem positive_residual (g : gram u s) (j r : ℕ) (c : ℕ → ℝ)
    (h : ¬ Recurs s r (2*j) c) :
    0 < dot (residual u j r c) (residual u j r c) :=
  lt_of_le_of_ne (dot_nonneg _) (fun hz => h ((residual_iff g j r c).mp hz.symm))

/-- Failure of strictness at even shift 2j gives an actual two-step
recurrence on the whole tail. The coefficient of the intermediate term is zero. -/
theorem plateau_iff (g : gram u s) (j : ℕ) (t : ℝ) :
    s (2*j+4) - 2*t*s (2*j+2) + t^2*s (2*j) = 0 ↔
      Recurs s 2 (2*j) (fun i => if i = 0 then t else 0) := by
  rw [← residual_iff g, ← gap_identity g]
  have e : residual u j 2 (fun i => if i = 0 then t else 0) =
      fun i => u (j+2) i - t * u j i := by
    funext i
    simp [residual]
  rw [e]

theorem strict_ratio (g : gram u s)
    (h : ∀ r N c, Recurs s r N c → 2 < r) (j : ℕ) :
    0 < s (2*j) ∧ s (2*j+2) / s (2*j) < s (2*j+4) / s (2*j+2) := by
  have hp (k : ℕ) : 0 < s (2*k) := by
    have h₀ := positive_residual g k 0 (fun _ => 0) (fun e => by have := h _ _ _ e; omega)
    have e : residual u k 0 (fun _ => 0) = u k := by funext i; simp [residual]
    rwa [e, g, ← two_mul] at h₀
  have h₁ := hp j
  have h₂ : 0 < s (2*j+2) := by simpa [mul_add] using hp (j+1)
  let t := s (2*j+2) / s (2*j)
  have he : t * s (2*j) = s (2*j+2) := div_mul_cancel₀ _ h₁.ne'
  have ht : 0 < s (2*j+4) - 2*t*s (2*j+2) + t^2*s (2*j) := by
    apply lt_of_le_of_ne
    · rw [← gap_identity g]
      exact dot_nonneg _
    · intro hz
      exact (lt_irrefl 2) (h _ _ _ ((plateau_iff g j t).mp hz.symm))
  refine ⟨h₁, (lt_div_iff₀ h₂).mpr ?_⟩
  change t * s (2*j+2) < _
  linarith only [ht, congrArg (fun x => t * x) he]

/-- The original strip partition sum, with its combinatorial definition. -/
theorem strip_gram (w : ℕ) (a : ℝ) : gram (walk w a) (partition w a) := by
  rw [partition_eq]
  exact DimerStrip.gram w a

theorem strip_strict {w : ℕ} (hw : 4 ≤ w) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < partition w a (2*j) ∧
      partition w a (2*j+2) / partition w a (2*j) <
      partition w a (2*j+4) / partition w a (2*j+2) := by
  apply strict_ratio (strip_gram w a) _ j
  intro r N c h
  have := width_bound w a ha r N c h
  omega

theorem strip_moment (w : ℕ) (a : ℝ) :
    moment (transfer (w := w) a) (basisVec ∅) = partition w a := by
  have e (n : ℕ) : orbit (transfer (w := w) a) (basisVec ∅) n = walk w a n := by
    induction n with
    | zero => funext A; simp [orbit, basisVec, walk, eq_comm]
    | succ n ih => rw [orbit, ih]; rfl
  rw [partition_eq]
  funext n
  rw [moment, dot_basis, e]; rfl

/-- The same cut used for the cubic lower bound applies to actual strips. -/
theorem strip_trace {w : ℕ} (hw : 4 ≤ w) {a : ℝ} (ha : 0 < a) (j n : ℕ) :
    (partition w a (2*j+2) / partition w a (2*j)) ^ n ≤
      periodic (transfer (w := w) a) (2*n) := by
  have h := (strip_strict hw ha j).1
  have h' : 0 < partition w a (2*j+2) := by
    simpa [mul_add] using (strip_strict hw ha (j+1)).1
  apply cut (DimerStrip.symmetric a) (basisVec ∅) j n (div_pos h' h).le
  · rwa [strip_moment]
  · rw [strip_moment, div_mul_cancel₀ _ h.ne']

/-- At the parity widths the nonzero residual guarantee extends all the way
to the superpolynomial order bound, at every shift. -/
theorem parity_residual {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (k j r : ℕ) (c : ℕ → ℝ)
    (hr : r < 2 * ∏ i ∈ range k, (2 * 3^i.succ + 1)) :
    0 < dot (residual (walk (3^(k+1)-1) (p/q : ℝ)) j r c)
      (residual (walk (3^(k+1)-1) (p/q : ℝ)) j r c) := by
  apply positive_residual (strip_gram _ _)
  intro e
  exact (not_le.mpr hr) (fixed_activity hp hq k r (2*j) c e).2

end DimerTransfer
