import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

/-!
# The finite-image obstruction for the Higman relations

We use the convention `x * y * x⁻¹ = y * y`. In any group a single finite-order
generator forces all four generators to be trivial. This gives the finite-image
obstruction without assuming that the ambient group is itself a presentation.
-/

namespace Switch.Higman

/-- The multiplicative order of 2 modulo the least prime factor of `n`
divides `m` and lies strictly between 1 and that prime. -/
theorem minFac_lt_of_pow {m n : ℕ} (hm : 0 < m) (hn : n ≠ 1)
    (h : 2 ^ m ≡ 1 [MOD n]) : m.minFac < n.minFac := by
  let p := n.minFac
  have hp : 1 < p := (Nat.minFac_prime hn).one_lt
  let : Fact (1 < p) := ⟨hp⟩
  let : NeZero p := ⟨(Nat.zero_lt_of_lt hp).ne'⟩
  have hpow : (2 : ZMod p) ^ m = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_two, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (2 ^ m) 1 p).mpr (h.of_dvd (Nat.minFac_dvd n))
  have hfin : IsOfFinOrder (2 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩
  have hne : (2 : ZMod p) ≠ 1 := by
    rw [one_add_one_eq_two.symm]
    exact add_ne_left.mpr one_ne_zero
  have hlo : 2 ≤ orderOf (2 : ZMod p) :=
    (Nat.two_le_iff _).mpr ⟨hfin.orderOf_pos.ne', mt orderOf_eq_one_iff.mp hne⟩
  calc
    m.minFac ≤ orderOf (2 : ZMod p) :=
      Nat.minFac_le_of_dvd hlo (orderOf_dvd_of_pow_eq_one hpow)
    _ = orderOf hfin.isUnit.unit := by rw [← orderOf_units, hfin.isUnit.unit_spec]
    _ ≤ Fintype.card (ZMod p)ˣ := orderOf_le_card_univ
    _ = p.totient := ZMod.card_units_eq_totient p
    _ < p := Nat.totient_lt p hp

variable {G : Type*} [Group G] {x y a b c d : G}

/-- Each application of conjugation doubles the exponent. -/
theorem conj_double_iterate (h : x * y * x⁻¹ = y * y) (n : ℕ) :
    x ^ n * y * (x ^ n)⁻¹ = y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      x ^ (n + 1) * y * (x ^ (n + 1))⁻¹ =
          x * (x ^ n * y * (x ^ n)⁻¹) * x⁻¹ := by
            simp only [pow_succ', mul_inv_rev, mul_assoc]
      _ = (x * y * x⁻¹) ^ (2 ^ n) := by rw [ih, conj_pow]
      _ = y ^ (2 ^ (n + 1)) := by rw [h, ← pow_two, ← pow_mul, pow_succ' 2 n]

/-- The order of `x` steps around its conjugation orbit fix `y`. -/
theorem order_modEq (h : x * y * x⁻¹ = y * y) :
    2 ^ orderOf x ≡ 1 [MOD orderOf y] := by
  apply (pow_eq_pow_iff_modEq (x := y)).mp
  rw [← conj_double_iterate h, pow_orderOf_eq_one]
  simp

/-- Finite order propagates along a directed edge of the Higman cycle. -/
theorem next_torsion (h : x * y * x⁻¹ = y * y) (hx : IsOfFinOrder x) :
    IsOfFinOrder y := by
  apply orderOf_ne_zero_iff.mp
  intro hy
  have hpow := order_modEq h
  rw [hy, Nat.modEq_zero_iff] at hpow
  exact (Nat.one_lt_two_pow hx.orderOf_pos.ne').ne' hpow

/-- Killing a generator kills its successor. -/
theorem next_one (h : x * y * x⁻¹ = y * y) (hx : x = 1) : y = 1 := by
  apply (mul_eq_left (a := y)).mp
  simpa only [hx, one_mul, inv_one, mul_one] using h.symm

/-- One finite-order generator suffices, even when the ambient group is infinite. -/
theorem trivial_of_finite_order
    (hab : a * b * a⁻¹ = b * b) (hbc : b * c * b⁻¹ = c * c)
    (hcd : c * d * c⁻¹ = d * d) (hda : d * a * d⁻¹ = a * a)
    (ha : IsOfFinOrder a) : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have h1 : a = 1 := by
    by_contra hna
    have hnd := mt (next_one hda) hna
    have hnc := mt (next_one hcd) hnd
    have hnb := mt (next_one hbc) hnc
    have hb := next_torsion hab ha
    have hc := next_torsion hbc hb
    have hd := next_torsion hcd hc
    exact lt_irrefl (orderOf a).minFac (calc
      (orderOf a).minFac < (orderOf b).minFac :=
        minFac_lt_of_pow ha.orderOf_pos (mt orderOf_eq_one_iff.mp hnb) (order_modEq hab)
      _ < (orderOf c).minFac :=
        minFac_lt_of_pow hb.orderOf_pos (mt orderOf_eq_one_iff.mp hnc) (order_modEq hbc)
      _ < (orderOf d).minFac :=
        minFac_lt_of_pow hc.orderOf_pos (mt orderOf_eq_one_iff.mp hnd) (order_modEq hcd)
      _ < (orderOf a).minFac :=
        minFac_lt_of_pow hd.orderOf_pos (mt orderOf_eq_one_iff.mp hna) (order_modEq hda))
  have h2 := next_one hab h1
  have h3 := next_one hbc h2
  exact ⟨h1, h2, h3, next_one hcd h3⟩

/-- In a finite group the only Higman quadruple is the identity quadruple. -/
theorem finite_trivial [Finite G]
    (hab : a * b * a⁻¹ = b * b) (hbc : b * c * b⁻¹ = c * c)
    (hcd : c * d * c⁻¹ = d * d) (hda : d * a * d⁻¹ = a * a) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 :=
  trivial_of_finite_order hab hbc hcd hda (isOfFinOrder_of_finite a)

variable {F : Type*} [Group F] [Finite F]

/-- Every homomorphism to a finite group kills the four distinguished elements. -/
theorem finite_image (f : G →* F)
    (hab : a * b * a⁻¹ = b * b) (hbc : b * c * b⁻¹ = c * c)
    (hcd : c * d * c⁻¹ = d * d) (hda : d * a * d⁻¹ = a * a) :
    f a = 1 ∧ f b = 1 ∧ f c = 1 ∧ f d = 1 := by
  apply finite_trivial
  · simpa only [map_mul, map_inv] using congrArg f hab
  · simpa only [map_mul, map_inv] using congrArg f hbc
  · simpa only [map_mul, map_inv] using congrArg f hcd
  · simpa only [map_mul, map_inv] using congrArg f hda

/-- If the quadruple generates, every homomorphism to a finite group is trivial. -/
theorem finite_hom_trivial (f : G →* F)
    (hab : a * b * a⁻¹ = b * b) (hbc : b * c * b⁻¹ = c * c)
    (hcd : c * d * c⁻¹ = d * d) (hda : d * a * d⁻¹ = a * a)
    (hgen : Subgroup.closure ({a, b, c, d} : Set G) = ⊤) : f = 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := finite_image f hab hbc hcd hda
  apply MonoidHom.ker_eq_top_iff.mp
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le f.ker).mpr
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  rcases hg with rfl | rfl | rfl | rfl <;> assumption

end Switch.Higman
