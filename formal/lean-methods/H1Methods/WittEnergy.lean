import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Data.Finsupp.Weight

/-!
Degree, energy and divisibility in powers of Witt vectors.
Inspired by the large-power argument in OpenAI, *The abc conjecture*,
§§2–3 (O745). Here the digit bound comes directly from the nilpotent
kernel of projection to digit zero in the truncated Witt ring.
The support estimates are hypotheses, without a dimension count.
-/

namespace H1Methods.WittEnergy

open WittVector

section Truncation

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

/-- Slots above zero are shifted, even if the ground ring has torsion. -/
lemma join_digits (a : R) (y : WittVector p R) (i : ℕ) :
    (teichmuller p a + verschiebung y).coeff (i + 1) = y.coeff i := by
  have h : ∀ j, (teichmuller p a).coeff j = 0 ∨ (verschiebung y).coeff j = 0 := by
    rintro (_ | j)
    · exact Or.inr (verschiebung_coeff_zero _)
    · exact Or.inl (teichmuller_coeff_pos p a _ j.succ_pos)
  rw [coeff_add_of_disjoint _ _ _ h, teichmuller_coeff_pos p a _ i.succ_pos, zero_add,
    verschiebung_coeff_add_one]

lemma split_digits (x : WittVector p R) :
    ∃ y : WittVector p R, x = teichmuller p (x.coeff 0) + verschiebung y := by
  refine ⟨WittVector.mk p (fun i => x.coeff (i + 1)), WittVector.ext ?_⟩
  rintro (_ | i)
  · rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
  · rw [join_digits]
    rfl

variable [CharP R p]

lemma frobenius_lift (a : R) :
    WittVector.frobenius (teichmuller p a) = teichmuller p (a ^ p) := by
  ext i
  rw [coeff_frobenius_charP]
  cases i with
  | zero => rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  | succ i =>
    rw [teichmuller_coeff_pos p _ _ i.succ_pos, teichmuller_coeff_pos p _ _ i.succ_pos,
      zero_pow hp.out.ne_zero]

/-- Teichmüller multiplication scales each slot by its own degree weight. -/
theorem mul_lift_coeff (x : WittVector p R) (a : R) (i : ℕ) :
    (x * teichmuller p a).coeff i = x.coeff i * a ^ (p ^ i) := by
  induction i generalizing x a with
  | zero => rw [mul_coeff_zero, teichmuller_coeff_zero, pow_zero, pow_one]
  | succ i ih =>
    obtain ⟨y, hy⟩ := split_digits x
    rw [hy, add_mul, ← map_mul, ← verschiebung_mul_frobenius, frobenius_lift,
      join_digits, join_digits, ih, ← pow_mul, ← pow_succ']

/-- Powers of a shifted vector vanish after truncation at the same length. -/
theorem truncate_shift_pow (y : WittVector p R) (n : ℕ) :
    truncate n (verschiebung y ^ n) = 0 := by
  have h : ∃ z : WittVector p R, verschiebung y ^ n = verschiebung^[n] z := by
    induction n with
    | zero => exact ⟨1, pow_zero _⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      rw [pow_succ, hw]
      exact ⟨_, iterate_verschiebung_mul w y n 1⟩
  obtain ⟨z, hz⟩ := h
  rw [hz, ← RingHom.mem_ker, mem_ker_truncate]
  exact fun _ hi => iterate_verschiebung_coeff_eq_zero z hi

/-- At most i factors in a surviving binomial term can come from b. -/
lemma dvd_add_pow {S : Type*} [CommSemiring S] {a b : S} {i : ℕ}
    (hb : b ^ (i + 1) = 0) (e : ℕ) : a ^ (e - i) ∣ (a + b) ^ e := by
  rw [add_pow]
  refine Finset.dvd_sum fun k _ => ?_
  by_cases h : e - i ≤ k
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow a h) _) _
  · rw [pow_eq_zero_of_le (show i + 1 ≤ e - k by omega) hb, mul_zero, zero_mul]
    exact dvd_zero _

/-- The i-th digit of a genuine Witt power pays at most i units
of loss, each worth p^i, even after multiplication by an arbitrary vector.
No invertibility of e or perfection is needed. -/
theorem pow_mul_coeff_dvd (x u : WittVector p R) (e i : ℕ) :
    x.coeff 0 ^ ((e - i) * p ^ i) ∣ (x ^ e * u).coeff i := by
  obtain ⟨y, hy⟩ := split_digits x
  have hnil : (truncate (i + 1) (verschiebung y)) ^ (i + 1) = 0 := by
    rw [← map_pow, truncate_shift_pow]
  have hd : truncate (i + 1) (teichmuller p (x.coeff 0) ^ (e - i)) ∣
      truncate (i + 1) (x ^ e) := by
    rw [map_pow, map_pow, hy, map_add, add_coeff_zero, teichmuller_coeff_zero,
      verschiebung_coeff_zero, add_zero]
    exact dvd_add_pow hnil e
  have hd' : truncate (i + 1) (teichmuller p (x.coeff 0) ^ (e - i)) ∣
      truncate (i + 1) (x ^ e * u) := by
    rw [map_mul]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨z, hz⟩ := hd'
  obtain ⟨w, rfl⟩ := truncate_surjective p (i + 1) R z
  rw [← map_mul, mul_comm _ w, ← map_pow] at hz
  have hc := congrArg (fun v : TruncatedWittVector p (i + 1) R => v.coeff ⟨i, Nat.lt_succ_self i⟩) hz
  simp only [coeff_truncate, mul_lift_coeff] at hc
  rw [hc, pow_mul]
  exact dvd_mul_left _ _

theorem pow_coeff_dvd (x : WittVector p R) (e i : ℕ) :
    x.coeff 0 ^ ((e - i) * p ^ i) ∣ (x ^ e).coeff i := by
  simpa only [mul_one] using pow_mul_coeff_dvd x 1 e i

end Truncation

section Weights

variable {σ A B : Type*} [CommSemiring A] [CommSemiring B]

/-- A degree, divisibility and cost inequality on slots extends additively
to every finitely supported exponent vector. -/
theorem weight_balance (d v c : σ → ℕ) (e : ℕ) (h : ∀ i, e * d i ≤ v i + c i)
    (m : σ →₀ ℕ) :
    e * m.weight d ≤ m.weight v + m.weight c := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, ← mul_add]
  exact Nat.mul_le_mul_left _ (h i)

/-- Degree above the energy cap has to occur in slot zero. -/
theorem digit_zero_excess (p : ℕ) (m : ℕ →₀ ℕ) :
    m.weight (fun i => p ^ i) - m.weight (fun i => i * p ^ i) ≤ m 0 := by
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Finsupp.weight_single_one_apply 0 m]
  refine (one_mul _).symm.le.trans (weight_balance _ _ _ 1 ?_ m)
  rintro (_ | i)
  · simp
  · rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ i.succ_pos).trans (Nat.le_add_left _ _)

/-- Check divisibility only on monomials actually present in P. Any other
variables may be absorbed into A and specialized through the coefficient map. -/
theorem eval_dvd_of_weight (φ : A →+* B) (f : σ → B) (a : B) (v : σ → ℕ)
    (P : MvPolynomial σ A) (k : ℕ) (hf : ∀ i, a ^ v i ∣ f i)
    (hk : ∀ m ∈ P.support, k ≤ m.weight v) :
    a ^ k ∣ MvPolynomial.eval₂Hom φ f P := by
  rw [P.as_sum, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow a (hk m hm)).trans ?_) _
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [mul_comm (m i), pow_mul]
  exact pow_dvd_pow_of_dvd (hf i) _

/-- A lower degree bound D and upper cost bound E suffice for one common
divisor. This works without a nonzero assumption on coefficients or a. -/
theorem eval_dvd_of_budget (φ : A →+* B) (f : σ → B) (a : B) (d c : σ → ℕ)
    (P : MvPolynomial σ A) (e D E : ℕ) (hf : ∀ i, a ^ (e * d i - c i) ∣ f i)
    (hd : ∀ m ∈ P.support, D ≤ m.weight d) (hc : ∀ m ∈ P.support, m.weight c ≤ E) :
    a ^ (e * D - E) ∣ MvPolynomial.eval₂Hom φ f P := by
  let v := fun i => e * d i - c i
  refine eval_dvd_of_weight φ f a v P _ hf fun m hm => ?_
  apply Nat.sub_le_iff_le_add.mpr
  exact (Nat.mul_le_mul_left e (hd m hm)).trans <|
    (weight_balance d v c e (fun _ => Nat.sub_le_iff_le_add.mp le_rfl) m).trans
      (Nat.add_le_add_left (hc m hm) _)

end Weights

section PowerSubstitution

variable {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CharP R p] [CommSemiring A]

/-- Substituting the slots of x^e times an arbitrary Witt multiplier into P
forces the excess weighted degree into a power of the first digit of x.
Both bounds refer to P before substitution. -/
theorem eval_pow_mul_dvd (φ : A →+* R) (x u : WittVector p R) (P : MvPolynomial ℕ A)
    (e D E : ℕ) (hd : ∀ m ∈ P.support, D ≤ m.weight (fun i => p ^ i))
    (hc : ∀ m ∈ P.support, m.weight (fun i => i * p ^ i) ≤ E) :
    x.coeff 0 ^ (e * D - E) ∣ MvPolynomial.eval₂Hom φ (x ^ e * u).coeff P := by
  refine eval_dvd_of_budget φ _ _ _ _ P e D E (fun i => ?_) hd hc
  rw [← Nat.mul_sub_right_distrib]
  exact pow_mul_coeff_dvd x u e i

theorem eval_pow_dvd (φ : A →+* R) (x : WittVector p R) (P : MvPolynomial ℕ A)
    (e D E : ℕ) (hd : ∀ m ∈ P.support, D ≤ m.weight (fun i => p ^ i))
    (hc : ∀ m ∈ P.support, m.weight (fun i => i * p ^ i) ≤ E) :
    x.coeff 0 ^ (e * D - E) ∣ MvPolynomial.eval₂Hom φ (x ^ e).coeff P := by
  simpa only [mul_one] using eval_pow_mul_dvd φ x 1 P e D E hd hc

/-- Universal slot substitution. The conclusion is polynomial divisibility
over R and therefore survives specialization, even over finite fields. -/
theorem bind_pow_dvd (p : ℕ) [Fact p.Prime] [CharP R p] (P : MvPolynomial ℕ R)
    (e D E : ℕ) (hd : ∀ m ∈ P.support, D ≤ m.weight (fun i => p ^ i))
    (hc : ∀ m ∈ P.support, m.weight (fun i => i * p ^ i) ≤ E) :
    MvPolynomial.X 0 ^ (e * D - E) ∣
      MvPolynomial.bind₁ ((WittVector.mk p MvPolynomial.X ^ e).coeff) P := by
  have h := eval_pow_dvd (R := MvPolynomial ℕ R) (A := R) (p := p)
    MvPolynomial.C (WittVector.mk p MvPolynomial.X) P e D E hd hc
  rw [WittVector.coeff_mk, MvPolynomial.eval₂Hom_C_eq_bind₁] at h
  exact h

end PowerSubstitution

end H1Methods.WittEnergy
