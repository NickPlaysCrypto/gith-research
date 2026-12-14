import Mathlib

/-! The polynomial step in the proof about Planck spectra.
Work over the algebraic closure K of the coefficient field with the other
coordinates fixed. A models K[X,t] with t integral over K[X]. -/

open Polynomial

namespace SpectrumRoots

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A]
  [Algebra K[X] A] [Algebra.IsIntegral K[X] A]

/-- If a power of t vanishes above the zeros of u and t divides f in the
extension, then every zero of u is a zero of f. -/
theorem root_transfer (hinj : Function.Injective (algebraMap K[X] A))
    {u f : K[X]} {n : ℕ} {t : A}
    (ht : algebraMap K[X] A u ∣ t ^ n) (hf : t ∣ algebraMap K[X] A f)
    {x : K} (hx : u.eval x = 0) : f.eval x = 0 := by
  let I := RingHom.ker (evalRingHom x)
  have : I.IsPrime := RingHom.ker_isPrime _
  have hk : RingHom.ker (algebraMap K[X] A) ≤ I := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨J, hJ, he⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) I hk
  have hu : u ∈ I := RingHom.mem_ker.mpr hx
  rw [← he, Ideal.mem_comap] at hu
  have hm := J.mem_of_dvd hf (hJ.mem_of_pow_mem n (J.mem_of_dvd ht hu))
  have h : f ∈ I := by rw [← he, Ideal.mem_comap]; exact hm
  exact RingHom.mem_ker.mp h

/-- The extreme coefficient g in an implicit equation must have at least d
distinct roots when t divides g(aX+b) and t^n contains X^d-c as a factor. -/
theorem binomial_obstruction [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (hinj : Function.Injective (algebraMap K[X] A))
    {a b c : K} (ha : a ≠ 0) (hc : c ≠ 0) {d n : ℕ} (hd : 0 < d)
    {g : K[X]} (hg : g ≠ 0) {t : A}
    (ht : algebraMap K[X] A (X ^ d - C c) ∣ t ^ n)
    (hf : t ∣ algebraMap K[X] A (g.comp (C a * X + C b))) :
    d ≤ g.roots.toFinset.card := by
  let u := (X ^ d - C c : K[X])
  have hsep : u.Separable := separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hd.ne') hc
  have hcard : u.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree]
    exact natDegree_X_pow_sub_C
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun x => a * x + b)
  · intro x hx
    have hu : u.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have he := root_transfer hinj ht hf hu
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr he)
  · intro x _ y _ h
    exact mul_left_cancel₀ ha (add_right_cancel h)

end SpectrumRoots
