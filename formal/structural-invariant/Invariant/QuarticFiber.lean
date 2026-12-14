import Invariant.PowerSum
import Invariant.Fiber

namespace Invariant
def multiplicity {ι : Type*} [Fintype ι] (x : ι → ℤ) (k : ℕ) :=
  (Finset.univ.filter fun i => (x i).natAbs = k).card

theorem C2_bound {ι : Type*} [Fintype ι] (x : ι → ℤ) (h : powerSum 4 x = 257) (i : ι) :
    (x i).natAbs ≤ 4 := by
  have bound : x i ^ 4 ≤ 257 := h ▸ Finset.single_le_sum (f := fun j => x j ^ 4)
    (fun j _ => by positivity) (Finset.mem_univ i)
  by_contra! bad
  have big := Nat.pow_le_pow_left bad 4
  have small : (x i).natAbs ^ 4 ≤ 257 := by
    exact_mod_cast (show ((x i).natAbs : ℤ)^4 ≤ 257 by
      simpa [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (show 0 ≤ x i ^ 4 by positivity)] using bound)
  change 625 ≤ _ at big
  omega

private theorem fourth_eq_indicators (z : ℤ) (h : z.natAbs ≤ 4) :
    z ^ 4 = (if z.natAbs = 1 then 1 else 0) + 16*(if z.natAbs = 2 then 1 else 0) +
      81*(if z.natAbs = 3 then 1 else 0) + 256*(if z.natAbs = 4 then 1 else 0) := by
  have habs : |z| ≤ 4 := by exact_mod_cast (Int.natCast_natAbs z ▸ (show (z.natAbs : ℤ) ≤ 4 by exact_mod_cast h))
  obtain ⟨_,_⟩ := abs_le.mp habs
  interval_cases z <;> decide

theorem C2_to_counts {ι : Type*} [Fintype ι] (x : ι → ℤ) (h : powerSum 4 x = 257) :
    (multiplicity x 1,multiplicity x 2,multiplicity x 3,multiplicity x 4) ∈ counts257 := by
  classical
  rw [C2_complete]
  have expand := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun i _ => fourth_eq_indicators (x i) (C2_bound x h i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at expand
  unfold powerSum at h
  unfold multiplicity
  exact_mod_cast expand.symm.trans h

def realize (a b c d : ℕ) : List ℤ :=
  List.replicate a 1 ++ List.replicate b 2 ++ List.replicate c 3 ++ List.replicate d 4

theorem C2_realize (a b c d : ℕ) (h : (a,b,c,d) ∈ counts257) :
    ((realize a b c d).map (· ^ 4)).sum = 257 := by
  have eqn := (C2_complete a b c d).mp h
  simp [realize, List.sum_replicate]
  exact_mod_cast (by omega : a+(b*16+(c*81+d*256)) = 257)

theorem C2_realize_counts (a b c d : ℕ) :
    let xs := realize a b c d
    (xs.count 1,xs.count 2,xs.count 3,xs.count 4) = (a,b,c,d) := by
  simp [realize, List.count_replicate]

end Invariant
