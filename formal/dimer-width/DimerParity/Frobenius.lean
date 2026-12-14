import DimerParity.Waves
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.LinearCombination

/-!
Period calculations for the transverse frequencies at powers of three.
F n denotes the n-fold Frobenius, so F n x = x^(2^n).
-/
open Finset Function
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2]

abbrev F (n : ℕ) : K →+* K := iterateFrobenius K 2 n
theorem Fadd (i j : ℕ) (x : K) : F (i+j) x = F i (F j x) :=
  iterateFrobenius_add_apply _ _ _ _ _
@[simp] theorem F0 (x : K) : F 0 x = x := by simp [F, iterateFrobenius_zero]
theorem Fnext (j : ℕ) (x : K) : F (j+1) x = (F j x)^2 := by
  rw [F, iterateFrobenius_def, iterateFrobenius_def, pow_succ, pow_mul]
theorem Fperiod (e : ℕ) (x : K) :
    F e x = x ↔ IsPeriodicPt (frobenius K 2) e x := by
  simp only [F, coe_iterateFrobenius]; rfl

theorem full_period {e : ℕ} {x : K}
    (hx : F (3^e * 3) x = x) (hs : F (3^e) x ≠ x) :
    minimalPeriod (frobenius K 2) x = 3^e * 3 := by
  have hd := ((Fperiod _ _).mp hx).minimalPeriod_dvd
  rw [← pow_succ] at hd ⊢
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  by_cases h : i = e+1
  · rw [he, h]
  exfalso
  apply hs
  rw [Fperiod, isPeriodicPt_iff_minimalPeriod_dvd, he]
  exact pow_dvd_pow _ (by omega)

theorem distinct {e : ℕ} {x : K}
    (hx : F (3^e * 3) x = x) (hs : F (3^e) x ≠ x) :
    Set.InjOn (fun j => F j x) ↑(range (3^e*3)) := by
  simp only [F, coe_iterateFrobenius, coe_range]
  have hp := full_period hx hs
  rw [← hp]
  exact iterate_injOn_Iio_minimalPeriod

theorem not_fixed {e : ℕ} {x : K} (hs : F e x ≠ x)
    (i : ℕ) : F e (F i x) ≠ F i x := by
  rw [← Fadd, Nat.add_comm, Fadd]
  exact fun h => hs ((F i).injective h)

theorem Ffreq (z : K) (i : ℕ) : F i (freq z) = freq (F i z) := by
  simp [freq, map_inv₀]

theorem residue (i : ℕ) : ∃ k : ℕ, 2^(3^i) + 1 = 3^(i+1) * (3*k+1) := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    let x := 2^(3^i)
    have hv : ∃ y : ℕ, x = 3*y+2 := by
      change x + 1 = _ at hk
      rw [pow_succ] at hk
      have aux (n a : ℕ) (he : n+1 = 3*a) : ∃ y : ℕ, n = 3*y+2 := ⟨a-1, by omega⟩
      apply aux x (3^i * (3*k+1))
      rw [hk]; ring
    obtain ⟨y, hy⟩ := hv
    refine ⟨k + (3*k+1) * (y^2+y), ?_⟩
    rw [pow_succ 3 i, pow_mul, pow_succ 3 (i+1)]
    change x^3+1 = _
    calc
      _ = (x+1)*3*(3*(y^2+y)+1) := by rw [hy]; ring
      _ = _ := by change x+1 = _ at hk; rw [hk]; ring

theorem inverse_frob {i : ℕ} {z : K} (hz : z^(3^(i+1)) = 1) :
    F (3^i) z = z⁻¹ := by
  obtain ⟨k,hk⟩ := residue i
  have h : F (3^i) z * z = 1 := by
    rw [F, iterateFrobenius_def, ← pow_succ, hk, pow_mul, hz, one_pow]
  exact eq_inv_of_mul_eq_one_left h

theorem primitive_ne {i : ℕ} {z : K} (hz : IsPrimitiveRoot z (3^(i+2))) :
    F (3^i) (freq z) ≠ freq z := by
  obtain ⟨k,hk⟩ := residue i
  have hn := hz.ne_zero (by positivity)
  have hc : F (3^i) z * z ≠ 1 := by
    rw [F, iterateFrobenius_def, ← pow_succ, hk, ne_eq, hz.pow_eq_one_iff_dvd, pow_succ 3 (i+1)]
    intro h
    have hd : 3 ∣ 3*k+1 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
    omega
  have hi : F (3^i) z ≠ z := by
    intro h
    have he : F (3^(i+1)) z = z := by
      rw [pow_succ, show 3^i*3 = 3^i+(3^i+3^i) by omega, Fadd, Fadd, h, h, h]
    have ht := he.symm.trans (inverse_frob hz.pow_eq_one)
    have he2 : z*z = 1 := by calc
      _ = z*z⁻¹ := by rw [← ht]
      _ = 1 := mul_inv_cancel₀ hn
    exact hc (by rw [h, he2])
  rw [Ffreq, freq, freq]
  intro he
  have eq := add_left_cancel he
  have hfn : F (3^i) z ≠ 0 := (map_ne_zero _).mpr hn
  set y := F (3^i) z
  have hy : y ≠ 0 := hfn
  have h : (y-z)*(y*z-1) = 0 := by
    field_simp at eq
    linear_combination eq
  exact mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hc) h

end DimerStrip.Parity
