import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Polynomial Set Filter Topology

namespace PhysicsLab.NestedHorizons

theorem log_not_rational_on_interval (p q : ℝ[X]) (l u : ℝ) (hl : 0 ≤ l) (hu : l < u)
    (hq : q ≠ 0) :
    ∃ x ∈ Ioo l u, p.eval x ≠ q.eval x * Real.log x := by
  by_contra! e
  have he : (X * derivative p) * q - p * (X * derivative q) = q * q := by
    apply eq_of_infinite_eval_eq
    apply (Ioo_infinite hu).mono
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt hl hx.1)
    have hlc : (fun y => p.eval y) =ᶠ[𝓝 x] fun y => q.eval y * Real.log y :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => e y hy)
    have hd := (p.hasDerivAt x).unique
      (((q.hasDerivAt x).mul (Real.hasDerivAt_log hx0)).congr_of_eventuallyEq hlc)
    change (derivative p).eval x =
      (derivative q).eval x * Real.log x + q.eval x * x⁻¹ at hd
    simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, eval_X, hd, e x hx]
    field_simp
    ring
  have bound (f : ℝ[X]) : (X * derivative f).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|n) h
    · omega
    rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt h, zero_mul]
  have top (f : ℝ[X]) :
      (X * derivative f).coeff f.natDegree = f.leadingCoeff * (f.natDegree : ℝ) := by
    generalize hn : f.natDegree = n
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, ← hn, coeff_natDegree]
  have hd : q.natDegree ≤ p.natDegree := by
    have h := (natDegree_sub_le ((X * derivative p) * q) (p * (X * derivative q))).trans
      (max_le (natDegree_mul_le_of_le (bound p) (le_refl q.natDegree))
        (natDegree_mul_le_of_le (le_refl p.natDegree) (bound q)))
    rw [he, natDegree_mul hq hq] at h
    omega
  have hc := congrArg (fun f : ℝ[X] => f.coeff (p.natDegree + q.natDegree)) he
  rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le (bound p) (le_refl q.natDegree),
    coeff_mul_add_eq_of_natDegree_le (le_refl p.natDegree) (bound q),
    top, top, coeff_natDegree, coeff_natDegree] at hc
  have hq' := leadingCoeff_ne_zero.mpr hq
  rcases hd.eq_or_lt with h | h
  · rw [← h, coeff_mul_add_eq_of_natDegree_le (le_refl _) (le_refl _), coeff_natDegree] at hc
    exact (mul_ne_zero hq' hq') (by rw [← hc]; ring)
  · have hp : p ≠ 0 := by
      intro hp
      rw [hp, natDegree_zero] at h
      omega
    have hh : (q * q).natDegree < p.natDegree + q.natDegree := by
      rw [natDegree_mul hq hq]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hh] at hc
    have hd' : (q.natDegree : ℝ) < p.natDegree := by exact_mod_cast h
    exact (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hq')
      (sub_ne_zero.mpr hd'.ne')) (by rw [← hc]; ring)

end PhysicsLab.NestedHorizons
