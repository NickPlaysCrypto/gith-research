import DimerParity.Modes
import Mathlib.LinearAlgebra.Vandermonde

/-!
The zero frequency separates even and odd lengths. For d distinct nonzero
signed products two Vandermonde tests give 2d independent columns.
-/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2] {w : ℕ} [NeZero w] {d : ℕ}

theorem zero_switch {u : Site w → K} (hu : adj u = 0) (v : State (Site w) K) (j : ℕ) :
    (create u (orbit w v (2*j)) = orbit w (create u v) (2*j) ∧
    lower u (orbit w v (2*j)) = orbit w (lower u v) (2*j)) ∧
    (create u (orbit w v (2*j+1)) = orbit w (lower u v) (2*j+1) ∧
    lower u (orbit w v (2*j+1)) = orbit w (create u v) (2*j+1)) := by
  have h0 : create u * col w K = col w K * lower u := by
    rw [col_lower, hu, show create (0 : Site w → K) = 0 by simp [create], add_zero]
  have ex (n) : create u (orbit w v (n+1)) = col w K (lower u (orbit w v n)) := by
    simp only [orbit, pow_succ', Module.End.mul_apply]
    rw [← Module.End.mul_apply, h0]; rfl
  have ey (n) : lower u (orbit w v (n+1)) = col w K (create u (orbit w v n)) := by
    simp only [orbit, pow_succ', Module.End.mul_apply]
    rw [← Module.End.mul_apply, ← col_create]; rfl
  have step (x : State (Site w) K) (n) : orbit w x (n+1) = col w K (orbit w x n) := by
    simp only [orbit, pow_succ', Module.End.mul_apply]
  induction j with
  | zero =>
    rw [ex, ey]
    simp [orbit]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    rw [ex (2*j+1+1), ey (2*j+1+1), ex (2*j+1), ey (2*j+1), ih.2.1, ih.2.2]
    simp only [step, and_self]

omit [CharP K 2] [NeZero w] in
theorem power_test (g : Fin d → K) (hg : Function.Injective g)
    (v : Fin d → State (Site w) K) (hv : ∀ j, v j ≠ 0) (c : Fin d → K)
    (h : ∀ i, ∑ j : Fin d, c j • ((g i ^ j.val) • v j) = 0) : ∀ j, c j = 0 := by
  intro j
  by_contra hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (hv j)
  have li := Matrix.linearIndependent_cols_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hg)
  have hz := Fintype.linearIndependent_iff.mp li (fun k => c k * v k x)
  apply mul_ne_zero hn hx
  apply hz _ j
  ext i
  have hh := congrFun (h i) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
    Matrix.vandermonde_apply] at hh ⊢
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hh

def times {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | .inl j => 2*j.val
  | .inr j => 2*j.val+1

theorem orbit_ne (v : State (Site w) K) (hv : v ≠ 0) (n : ℕ) : orbit w v n ≠ 0 := by
  intro h
  apply hv
  apply (col_injective.iterate n)
  rw [← Module.End.pow_apply, ← Module.End.pow_apply, map_zero]
  exact h

theorem independence (s : Finset K) (hs : ∀ t ∈ insert 0 s, mode w t) (h0 : 0 ∉ s)
    (g : Fin d → K) (hg : Function.Injective g) (hn : ∀ i, g i ≠ 0)
    (hm : ∀ i, g i ∈ signs s) :
    LinearIndependent K (fun j : Fin d ⊕ Fin d => orbit w (empty : State (Site w) K) (times j)) := by
  have hsu : ∀ t, ∃ u : Site w → K, t ∈ insert 0 s →
      symmSite u ∧ u ≠ 0 ∧ adj u = t • u := by
    intro t
    by_cases ht : t ∈ insert 0 s
    · obtain ⟨u,hu⟩ := hs t ht
      exact ⟨u, fun _ => hu⟩
    exact ⟨0, fun h => (ht h).elim⟩
  choose u hu using hsu
  obtain ⟨v,hv,hf,hp⟩ := propagate u s (fun t ht => hu t (mem_insert_of_mem ht))
  obtain ⟨hu0,nu,eu⟩ := hu 0 (by simp)
  have hnz := (advance h0 nu (fun t ht => (hu t ht).2.2) hv hf).1
  have zl : lower (u 0) v = 0 := hf _ fun t ht => pair_zero hu0 (hu t (mem_insert_of_mem ht)).1
  rw [zero_smul] at eu
  have sw := zero_switch eu v
  simp only [zl, show ∀ n, orbit w (0 : State (Site w) K) n = 0 by simp [orbit]] at sw
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have gx : Function.Injective (fun i => g i ^ 2) :=
    fun _ _ h => hg ((frobenius_inj K 2) h)
  have eq (i : Fin d) :
      ∑ j : Fin d, c (.inl j) • g i ^ (2*j.val) • orbit w v (2*j.val) +
      ∑ j : Fin d, c (.inr j) • g i ^ (2*j.val+1) • orbit w v (2*j.val+1) = 0 := by
    obtain ⟨P,hP⟩ := hp _ (hm i)
    have h := congrArg P hc
    simpa only [Fintype.sum_sum_type, times, map_add, map_sum, map_smul, hP, map_zero] using h
  rintro (j|j)
  · refine power_test _ gx _ (fun j => orbit_ne _ hnz (2*j.val)) (fun l => c (.inl l)) ?_ j
    intro i
    have hh := congrArg (create (u 0)) (eq i)
    simp only [map_add, map_sum, map_smul, (sw _).1.1, (sw _).2.1, smul_zero, sum_const_zero,
      add_zero, map_zero] at hh
    simpa only [pow_mul] using hh
  · refine power_test _ gx _ (fun j => orbit_ne _ hnz (2*j.val+1)) (fun l => c (.inr l)) ?_ j
    intro i
    have hh := congrArg (lower (u 0)) (eq i)
    simp only [map_add, map_sum, map_smul, (sw _).1.2, (sw _).2.2, smul_zero, sum_const_zero,
      zero_add, map_zero] at hh
    apply (smul_eq_zero.mp (show g i • _ = (0 : State (Site w) K) from ?_)).resolve_left (hn i)
    rw [smul_sum]
    convert hh using 1
    apply sum_congr rfl
    intro j _
    simp only [pow_add, pow_one, pow_mul, smul_smul]
    congr 1
    ring

end DimerStrip.Parity
