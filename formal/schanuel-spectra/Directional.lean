import Mathlib

/-!
# Tangent directions for exponential equations

An argument w transcendental over the coefficient field solves G(w,v)=0.
A derivation killing the coefficients and satisfying v' = v w' must kill w.
No simplicity assumption on the zero of the analytic function is needed.
-/

noncomputable section

namespace Directional

open Polynomial Differential Module

variable {L : Type*} [Field L] [CharZero L] [Differential L]

def scaleD (w : L) : Module.End ℤ L :=
  (w′)⁻¹ • (Differential.deriv (R := L)).toLinearMap

omit [CharZero L] in
theorem scaleD_apply (w y : L) : scaleD w y = (w′)⁻¹ * y′ := rfl

theorem shift_monomial {w v b : L} (hw : w′ ≠ 0) (hv : v′ = v * w′)
    (hb : b′ = 0) (i j : ℕ) :
    (scaleD w - (i : ℤ) • (1 : Module.End ℤ L)) (b * w ^ j * v ^ i) =
      (b * j) * w ^ (j - 1) * v ^ i := by
  change scaleD w (b * w ^ j * v ^ i) - (i : ℤ) • (b * w ^ j * v ^ i) = _
  simp only [scaleD_apply, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    hb, hv, nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]
  cases i with
  | zero => simp; field_simp
  | succ i =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring

theorem monomial_mem {w v b : L} (hw : w′ ≠ 0) (hv : v′ = v * w′)
    (hb : b′ = 0) (i j : ℕ) :
    b * w ^ j * v ^ i ∈ (scaleD w).maxGenEigenspace (i : ℤ) := by
  rw [Module.End.mem_maxGenEigenspace]
  induction j generalizing b with
  | zero =>
    refine ⟨1, ?_⟩
    rw [pow_one, shift_monomial hw hv hb]
    simp
  | succ j ih =>
    have hd : (b * (↑(j + 1) : L))′ = 0 := by simp [Derivation.leibniz, hb]
    obtain ⟨k, hk⟩ := ih hd
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Module.End.mul_apply, shift_monomial hw hv hb]
    exact hk

variable {F : Type*} [Field F] [Algebra F L]

def atPair (p : F[X][X]) (w v : L) : L :=
  eval₂ (aeval w).toRingHom v p

theorem frozen_solution {w v : L} {G : F[X][X]}
    (hw : Transcendental F w) (hv : v ≠ 0) (hexp : v′ = v * w′)
    (hG : G ≠ 0) (heq : atPair G w v = 0)
    (hc : ∀ i j : ℕ, (algebraMap F L ((G.coeff i).coeff j))′ = 0) :
    w′ = 0 := by
  by_contra hd
  let f : ℕ → L := fun i => aeval w (G.coeff i) * v ^ i
  have hmem (i : ℕ) : f i ∈ (scaleD w).maxGenEigenspace (i : ℤ) := by
    unfold f
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    exact Submodule.sum_mem _ fun j _ => monomial_mem hd hexp (hc i j) i j
  have hind := (scaleD w).independent_maxGenEigenspace.comp (Nat.cast_injective (R := ℤ))
  have hsum : ∑ i ∈ G.support, f i = 0 := by
    rwa [atPair, eval₂_eq_sum, Polynomial.sum_def] at heq
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
    G.support f (fun i _ => hmem i) hsum
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hG
  have hz' : aeval w (G.coeff i) = 0 :=
    (mul_eq_zero.mp (hz i hi)).resolve_right (pow_ne_zero i hv)
  exact (mem_support_iff.mp hi) ((transcendental_iff_injective.mp hw) (hz'.trans (map_zero _).symm))

end Directional
