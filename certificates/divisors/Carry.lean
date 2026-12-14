import Symbolic

open Polynomial
namespace ProductProof

-- At a nonzero integer root, the first nonzero coefficient is a multiple of the root.
theorem carry_at_root {P : ℤ[X]} (nz : P ≠ 0) {z : ℤ} (hz : z ≠ 0)
    (hv : P.eval z = 0) :
    ∃ k : ℕ, (∀ j < k, P.coeff j = 0) ∧ P.coeff k ≠ 0 ∧ z ∣ P.coeff k := by
  classical
  have ex : ∃ k, P.coeff k ≠ 0 := by
    by_contra no
    apply nz
    ext j
    rw [coeff_zero]
    exact by_contra fun h => no ⟨j,h⟩
  let k := Nat.find ex
  have first : ∀ j < k, P.coeff j = 0 := by
    intro j hj
    by_contra ne
    exact (Nat.not_le_of_gt hj) (Nat.find_min' ex ne)
  refine ⟨k, first,Nat.find_spec ex,?_⟩
  obtain ⟨Q,hq⟩ := X_pow_dvd_iff.mpr first
  rw [hq,eval_mul,eval_pow,eval_X] at hv
  have root : Q.IsRoot z := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero k hz)
  have eq : P.coeff k = Q.coeff 0 := by
    rw [hq,coeff_X_pow_mul']
    simp
  rw [eq]
  exact root.dvd_coeff_zero

-- A rearrangement valid at one 2^t must have a nonzero carry of size at least 2^t.
theorem necessary_carry {a b : ℕ} (ha : 0 < a) (t : ℕ)
    (blocks : List ℤ[X]) (Q : ℤ[X])
    (small : ∀ f ∈ blocks, 0 < f.eval (2^t) ∧ f.eval (2^t) < (2:ℤ)^(a*t+b)-5)
    (num : blocks.prod.eval (2^t) = ((2:ℤ)^(a*t+b)-5) * Q.eval (2^t)) :
    ∃ k : ℕ, let d := (blocks.prod - target a b * Q).coeff k
             d ≠ 0 ∧ (2:ℤ)^t ∣ d ∧ 2^t ≤ d.natAbs := by
  have nz : blocks.prod - target a b * Q ≠ 0 := by
    intro h
    exact no_small_blocks ha t blocks small ⟨Q,sub_eq_zero.mp h⟩
  have root : (blocks.prod - target a b * Q).eval (2^t) = 0 := by
    rw [eval_sub,eval_mul,eval_target,num,sub_self]
  obtain ⟨k,_,ne,dv⟩ := carry_at_root nz (pow_ne_zero t (by decide)) root
  refine ⟨k,ne,dv,?_⟩
  have hd := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow] at hd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd
#print axioms carry_at_root
#print axioms necessary_carry
end ProductProof

namespace ProductProof
-- Uniform numerical threshold. The auxiliary polynomial Q can include all other targets.
set_option exponentiation.threshold 6000 in
theorem large_gap {a b : ℕ} (ha : 0 < a) (t : ℕ) (ht : 5796 ≤ t)
    (blocks : List ℤ[X]) (Q : ℤ[X])
    (small : ∀ f ∈ blocks, 0 < f.eval (2^t) ∧ f.eval (2^t) < (2:ℤ)^(a*t+b)-5)
    (bounded : ∀ k, (blocks.prod.coeff k).natAbs ≤ 2^5600 ∧
      ((target a b * Q).coeff k).natAbs ≤ 2^296) :
    blocks.prod.eval (2^t) ≠ ((2:ℤ)^(a*t+b)-5) * Q.eval (2^t) := by
  intro num
  obtain ⟨k,_,_,size⟩ := necessary_carry ha t blocks Q small num
  have upper := bounded k
  rw [coeff_sub] at size
  have le := Int.natAbs_sub_le (blocks.prod.coeff k) ((target a b * Q).coeff k)
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have gap : (2:ℕ)^5600 + 2^296 < 2^5796 := by decide +kernel
  exact (not_le_of_gt gap) (lower.trans (size.trans (le.trans (Nat.add_le_add upper.1 upper.2))))
#print axioms large_gap
end ProductProof
