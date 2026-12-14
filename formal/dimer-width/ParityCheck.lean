import DimerParity
open DimerStrip

#print DimerStrip.Legal
#print DimerStrip.Covered
#print DimerStrip.partition
#print DimerStrip.Recurs
#print DimerStrip.recurrenceOrder
#check DimerStrip.odd_ratio_bound
#check DimerStrip.fixed_activity
#check DimerStrip.odd_ratio_superpolynomial
#check DimerStrip.unit_superpolynomial
#check DimerStrip.no_polynomial_order
#check DimerStrip.beyond_polynomial
#check DimerStrip.unit_beyond_polynomial
#print axioms DimerStrip.odd_ratio_bound
#print axioms DimerStrip.fixed_activity
#print axioms DimerStrip.odd_ratio_superpolynomial
#print axioms DimerStrip.unit_superpolynomial
#print axioms DimerStrip.no_polynomial_order
#print axioms DimerStrip.beyond_polynomial
#print axioms DimerStrip.unit_beyond_polynomial

#check DimerStrip.exists_order_le
#print axioms DimerStrip.exists_order_le
#check DimerStrip.order_attained
#print axioms DimerStrip.order_attained
#check DimerStrip.least_order
#print axioms DimerStrip.least_order
#check DimerStrip.manuscript
#print axioms DimerStrip.manuscript
#check DimerStrip.minimum_beyond_polynomial
#print axioms DimerStrip.minimum_beyond_polynomial
#check DimerStrip.eventual_minimum
#print axioms DimerStrip.eventual_minimum
#check DimerStrip.unit_minimum
#print axioms DimerStrip.unit_minimum

-- Restate the original one-based indexing independently of the proof.
example (k p q r N : ℕ) (hk : 1 ≤ k) (hp : Odd p) (hq : Odd q) (c : ℕ → ℝ)
    (h : ∀ n ≥ N, partition (3^k-1) (p/q : ℝ) (n+r) =
      ∑ j ∈ Finset.range r, c j * partition (3^k-1) (p/q : ℝ) (n+j)) :
    2^k * 3^(k*(k-1)/2) ≤ 2 * (∏ i ∈ Finset.Ico 1 k, (2 * 3^i + 1)) ∧
    2 * (∏ i ∈ Finset.Ico 1 k, (2 * 3^i + 1)) ≤ r := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Finset.prod_Ico_eq_prod_range]
    simpa [Nat.add_comm 1] using fixed_activity hp hq k r N c h
