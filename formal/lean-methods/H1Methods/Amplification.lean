import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
Odd-power amplification, inspired by Levent Alpöge, *Analytic number theory
and quadratic reciprocity*, Proposition 14 and Lemma 15 (A22).
Only the finite character sum and the descent from a supplied limit are proved.
-/

namespace H1Methods.Amplification

open Finset

lemma consecutive_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n m : ℕ) :
    ∑ i ∈ range (n * m), f i =
      ∑ k ∈ range m, ∑ j ∈ range n, f (n * k + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Orthogonality of a primitive cyclic character, including nonunit frequencies. -/
theorem character_sum {p : ℕ} {w : R} (hw : IsPrimitiveRoot w p) (r : ℕ) :
    ∑ k ∈ range p, (w ^ r) ^ k = if p ∣ r then (p : R) else 0 := by
  split_ifs with h
  · rw [(hw.pow_eq_one_iff_dvd r).mpr h]
    simp
  · have hne := sub_ne_zero.mpr (mt (hw.pow_eq_one_iff_dvd r).mp h)
    apply (mul_eq_zero.mp _).resolve_right hne
    rw [geom_sum_mul, ← pow_mul, mul_comm r, pow_mul, hw.pow_eq_one, one_pow, sub_self]

/-- Quadratic Gauss sum in the cyclic coordinate associated to z. -/
def gauss (n : ℕ) (z : R) : R := ∑ i ∈ range n, z ^ (i ^ 2)

/-- Summing over the highest digit kills every residue except the multiples of p. -/
theorem top_digit {p n : ℕ} (hp : 0 < p) (ho : p.Coprime 2) (hn : 0 < n)
    {z : R} (hz : IsPrimitiveRoot z (p * n * p)) (j : ℕ) :
    ∑ k ∈ range p, z ^ ((p * n * k + j) ^ 2) =
      z ^ (j ^ 2) * (if p ∣ j then (p : R) else 0) := by
  have hw : IsPrimitiveRoot (z ^ (p * n)) p :=
    hz.pow (Nat.mul_pos (Nat.mul_pos hp hn) hp) rfl
  have hdiv : p ∣ 2 * j ↔ p ∣ j :=
    ⟨ho.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  have hs := character_sum hw (2 * j)
  simp only [hdiv] at hs
  rw [← hs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hex : (p * n * k + j) ^ 2 =
      j ^ 2 + p * n * (2 * j) * k + p * n * p * (n * k ^ 2) := by ring
  rw [hex, pow_add, pow_mul z (p * n * p), hz.pow_eq_one, one_pow, mul_one,
    pow_add, pow_mul z (p * n * (2 * j)), pow_mul z (p * n)]

/-- Two powers of an odd modulus give one scalar factor. Primality is unnecessary. -/
theorem gauss_lift {p n : ℕ} (hp : 0 < p) (ho : p.Coprime 2) (hn : 0 < n)
    {z : R} (hz : IsPrimitiveRoot z (p * n * p)) :
    gauss (p * n * p) z = p * gauss n (z ^ (p ^ 2)) := by
  unfold gauss
  rw [consecutive_blocks, sum_comm]
  simp_rw [top_digit hp ho hn hz]
  rw [consecutive_blocks, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · rw [add_zero, if_pos (dvd_mul_right p k), mul_pow, pow_mul, mul_comm]
  · intro j hj hj0
    have hnd : ¬ p ∣ p * k + j := by
      intro h
      have hd := (Nat.dvd_add_right (dvd_mul_right p k)).mp h
      exact (not_le.mpr (mem_range.mp hj)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd)
    rw [if_neg hnd, mul_zero]

/-- Iterating the cancellation over a compatible tower of roots. -/
theorem odd_power {p : ℕ} (hp : 0 < p) (ho : p.Coprime 2)
    (z : ℕ → R) (hz : ∀ k, IsPrimitiveRoot (z k) (p ^ (2 * k + 1)))
    (ht : ∀ k, z (k + 1) ^ (p ^ 2) = z k) (k : ℕ) :
    gauss (p ^ (2 * k + 1)) (z k) = (p : R) ^ k * gauss p (z 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : p ^ (2 * (k + 1) + 1) = p * p ^ (2 * k + 1) * p := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, pow_succ,
        pow_succ' p (2 * k + 1)]
    have hroot := hz (k + 1)
    rw [h] at hroot
    rw [h, gauss_lift hp ho (pow_pos hp _) hroot, ht, ih, pow_succ', mul_assoc]

/-- An invariant measured to arbitrarily small error is determined exactly. -/
theorem exact_of_shrinking {X : Type*} [MetricSpace X] {u : ℕ → X} {x y : X}
    (hinv : ∀ k, u k = x) (herr : ∀ ε : ℝ, 0 < ε → ∃ k, dist (u k) y < ε) : x = y := by
  by_contra h
  obtain ⟨k, hk⟩ := herr _ (dist_pos.mpr h)
  rw [hinv] at hk
  exact lt_irrefl _ hk

/-- The analytic approximation on the tower is an input. Its exact value
at the original modulus follows from odd-power invariance. -/
theorem gauss_exact_of_shrinking {K : Type*} [Field K] [MetricSpace K]
    {p : ℕ} (hp : 0 < p) (ho : p.Coprime 2) (hpK : (p : K) ≠ 0)
    (z : ℕ → K) (hz : ∀ k, IsPrimitiveRoot (z k) (p ^ (2 * k + 1)))
    (ht : ∀ k, z (k + 1) ^ (p ^ 2) = z k) (y : K)
    (herr : ∀ ε : ℝ, 0 < ε → ∃ k,
      dist (gauss (p ^ (2 * k + 1)) (z k) / (p : K) ^ k) y < ε) :
    gauss p (z 0) = y := by
  refine exact_of_shrinking (u := fun k => gauss (p ^ (2 * k + 1)) (z k) / (p : K) ^ k)
    (fun k => ?_) herr
  rw [odd_power hp ho z hz ht, mul_div_cancel_left₀ _ (pow_ne_zero k hpK)]

end H1Methods.Amplification
