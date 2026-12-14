import Mathlib.NumberTheory.PowModTotient

namespace PairReduction
variable {G : Type*} [CommGroup G] (x y : G)

def row (a b : ℤ) : Prop := x ^ a = y ^ b

theorem start (s t : ℤ) :
    (x ^ s = y ∧ x ^ t = y) ↔ row x y (t-s) 0 ∧ row x y s 1 := by
  simp only [row, zpow_zero, zpow_one, zpow_sub, mul_inv_eq_one]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨k.trans h.symm, h⟩
  · rintro ⟨k,h⟩
    exact ⟨h,k.trans h⟩

theorem step (a b c d q : ℤ) :
    (row x y a b ∧ row x y c d) ↔
      (row x y c d ∧ row x y (a-q*c) (b-q*d)) := by
  unfold row
  rw [zpow_sub, zpow_sub, mul_comm q c, mul_comm q d, zpow_mul, zpow_mul]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨k, by rw [h,k]⟩
  · rintro ⟨k,h⟩
    rw [k] at h
    exact ⟨mul_right_cancel h,k⟩

theorem negative (a b : ℕ) :
    row x y a (-(b : ℤ)) ↔ x^a * y^b = 1 := by
  simp only [row, zpow_neg, zpow_natCast, eq_inv_iff_mul_eq_one]
#print axioms start
#print axioms step
#print axioms negative
end PairReduction

namespace PairReduction
-- Once coprimality is known, every assignment of nontrivial divisors is injective.
theorem distinct_divisors {S : Type*} {N d : S → ℕ}
    (pairs : ∀ i j, i ≠ j → Nat.gcd (N i) (N j) = 1)
    (big : ∀ i, 1 < d i) (div : ∀ i, d i ∣ N i) :
    Function.Injective d := by
  intro i j eq
  by_contra h
  have hc : d i ∣ Nat.gcd (N i) (N j) :=
    Nat.dvd_gcd (div i) (by rw [eq]; exact div j)
  rw [pairs i j h] at hc
  exact (Nat.not_le_of_lt (big i)) (Nat.le_of_dvd (by decide) hc)
#print axioms distinct_divisors
end PairReduction
