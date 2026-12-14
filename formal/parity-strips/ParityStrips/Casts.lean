import ParityStrips.Grid

/-! Changing the coefficient ring leaves the local occupancy tests unchanged. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips
variable {w : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
  (a : Fin w → R) (v : State (Fin w) R)

theorem map_stamp (m : Fin w → ℤ) (A : Finset (Fin w)) :
    f (stamp m v A) = stamp m (f ∘ v) A := by
  simp [stamp, map_sum, apply_ite f]

theorem map_singles (s : Finset (Fin w)) :
    f ∘ (singles a s v) = singles (f ∘ a) s (f ∘ v) := by
  funext A
  simp [singles, LinearMap.sum_apply, Finset.sum_apply, map_sum, map_prod, map_stamp,
    Function.comp_def]

theorem map_fill :
    f ∘ (fill (vertical w) univ v) = fill (vertical w) univ (f ∘ v) := by
  funext A
  simp [fill, LinearMap.sum_apply, Finset.sum_apply, map_sum, map_stamp]

theorem map_strip (n : ℕ) : f ∘ strip a n = strip (f ∘ a) n := by
  induction n with
  | zero => funext A; simp [strip_zero, empty]
  | succ n ih =>
    rw [strip_next, strip_next, column, column, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply]
    change J (f ∘ (fill (vertical w) univ (singles a univ (strip a n)))) = _
    rw [map_fill, map_singles, ih]

theorem map_partition (n : ℕ) : f (partition a n) = partition (f ∘ a) n :=
  congrFun (map_strip f a n) ∅

end ParityStrips
