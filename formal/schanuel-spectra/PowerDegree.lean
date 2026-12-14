import Mathlib

/-!
# Exponential degree at a rational dependence

K is the field of prior coefficients with the target argument adjoined.
The target exponential u has irreducible polynomial p over K. The step
exponential v satisfies v^N = c u^k. We bound the degree of *any*
annihilator of v and construct the matching power substitution.
-/

noncomputable section

namespace PowerDegree

open Polynomial Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The gcd ignores the exponent zero automatically. -/
def period (p : K[X]) : ℕ := p.support.gcd id

theorem period_pos {p : K[X]} (hp : Irreducible p) : 0 < period p := by
  have hd : period p ∣ p.natDegree :=
    Finset.gcd_dvd (f := id) (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero))
  exact Nat.pos_of_dvd_of_pos hd hp.natDegree_pos

theorem dense_period {p : K[X]} (h : p.coeff 1 ≠ 0) : period p = 1 := by
  exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd (f := id) (mem_support_iff.mpr h))

theorem recover {p : K[X]} (hg : 0 < period p) :
    expand K (period p) (contract (period p) p) = p := by
  ext n
  rw [coeff_expand hg, coeff_contract hg.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra he
    exact h (Finset.gcd_dvd (f := id) (mem_support_iff.mpr (Ne.symm he)))

/-- The upper bound is attained by using u raised to the support gcd. -/
theorem contraction {p : K[X]} (hp : Irreducible p) {u : L} (hu : aeval u p = 0) :
    ∃ q : K[X], q ≠ 0 ∧ aeval (u ^ period p) q = 0 ∧
      q.natDegree * period p = p.natDegree := by
  have he := recover (period_pos hp)
  refine ⟨contract (period p) p, ?_, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at he
    exact hp.ne_zero he.symm
  · have ht := congrArg (aeval u) he
    rw [expand_eq_comp_X_pow, aeval_comp, map_pow, aeval_X, hu] at ht
    exact ht
  · rw [← natDegree_expand, he]

/-- A scalar rotation preserving a root of p preserves every occupied exponent. -/
theorem rotation {p : K[X]} (hp : Irreducible p) (h0 : p.coeff 0 ≠ 0)
    {x : L} (hx : aeval x p = 0) {r : K}
    (hr : aeval (algebraMap K L r * x) p = 0) : r ^ period p = 1 := by
  let q := p.comp (C r * X)
  have hq : q.coeff 0 = p.coeff 0 := by simp [q]
  have hne : q ≠ 0 := fun h => h0 (by rw [← hq, h, coeff_zero])
  have he : aeval x q = 0 := by
    simpa only [q, aeval_comp, map_mul, aeval_C, aeval_X] using hr
  have hdiv := minpoly.dvd K x he
  rw [← minpoly.eq_of_irreducible hp hx] at hdiv
  obtain ⟨s, hs⟩ := dvd_trans (dvd_mul_right p _) hdiv
  have hle : q.natDegree ≤ p.natDegree := by
    calc
      _ ≤ p.natDegree * (C r * X).natDegree := natDegree_comp_le
      _ ≤ p.natDegree * X.natDegree := Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)
      _ = p.natDegree := by simp
  have hsn : s ≠ 0 := fun hz => hne (by rw [hs, hz, mul_zero])
  have hsd : s.natDegree = 0 := by
    rw [hs, natDegree_mul hp.ne_zero hsn] at hle
    omega
  have hs1 : s.coeff 0 = 1 := by
    rw [hs, eq_C_of_natDegree_eq_zero hsd, coeff_mul_C] at hq
    exact mul_left_cancel₀ h0 (hq.trans (mul_one _).symm)
  have hqp : q = p := by rw [hs, eq_C_of_natDegree_eq_zero hsd, hs1, C_1, mul_one]
  rw [← orderOf_dvd_iff_pow_eq_one]
  apply Finset.dvd_gcd
  intro n hn
  change orderOf r ∣ n
  rw [orderOf_dvd_iff_pow_eq_one]
  have heq := congrArg (fun f : K[X] => f.coeff n) hqp
  simp only [q, comp_C_mul_X_coeff] at heq
  exact mul_left_cancel₀ (mem_support_iff.mp hn) (heq.trans (mul_one _).symm)

theorem same_power {p : K[X]} (hp : Irreducible p) (h0 : p.coeff 0 ≠ 0)
    {x y : L} (hx : aeval x p = 0) (hy : aeval y p = 0) (hxn : x ≠ 0)
    {k : ℤ} (hk : x ^ k = y ^ k)
    (ht : ∀ z : L, z ^ k = 1 → ∃ r : K, algebraMap K L r = z) :
    x ^ period p = y ^ period p := by
  have hz : (y / x) ^ k = 1 := by rw [div_zpow, ← hk, div_self (zpow_ne_zero _ hxn)]
  obtain ⟨r, hr⟩ := ht _ hz
  have hry : algebraMap K L r * x = y := by rw [hr, div_mul_cancel₀ _ hxn]
  have hrot := rotation hp h0 hx (r := r) (by rw [hry]; exact hy)
  rw [← hry, mul_pow, ← map_pow, hrot, map_one, one_mul]

theorem fiber_bound {s : Finset L} {g : ℕ} (hg : 0 < g)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ^ g = y ^ g) : s.card ≤ g := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    let f : L[X] := X^g - C (x^g)
    have hd : f.natDegree = g := natDegree_X_pow_sub_C
    have hn : f ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hd
      omega
    have sub : s ⊆ f.roots.toFinset := by
      intro y hy
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots hn, IsRoot.def]
      simp [f, h y hy x hx]
    exact (card_le_card sub).trans (f.roots.toFinset_card_le.trans
      ((card_roots' f).trans hd.le))
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- Here the field contains the roots of unity of the order used in
the power comparison. No assumption about the size of any orbit. -/
theorem degree_bound [CharZero K] [IsAlgClosed L] [Normal K L]
    {p q : K[X]} (hp : Irreducible p) (h0 : p.coeff 0 ≠ 0)
    {u v : L} (hu : aeval u p = 0) (hun : u ≠ 0) (hq : q ≠ 0) (hv : aeval v q = 0)
    {c : K} (hc : c ≠ 0) {k : ℤ} {N : ℕ}
    (ht : ∀ z : L, z ^ k = 1 → ∃ r : K, algebraMap K L r = z)
    (hpow : v ^ N = algebraMap K L c * u ^ k) :
    p.natDegree ≤ q.natDegree * period p := by
  classical
  let S := (p.aroots L).toFinset
  let T := (q.aroots L).toFinset
  have hs : S.card = p.natDegree := by
    have hn : (p.aroots L).Nodup := nodup_roots hp.separable.map
    exact (Multiset.toFinset_card_of_nodup hn).trans IsAlgClosed.card_aroots_eq_natDegree
  have ht' : T.card ≤ q.natDegree :=
    (q.aroots L).toFinset_card_le.trans IsAlgClosed.card_aroots_eq_natDegree.le
  have ha : IsAlgebraic K u := ⟨p, hp.ne_zero, hu⟩
  have hroot (x : L) (hx : x ∈ S) : aeval x p = 0 :=
    (mem_aroots.mp (Multiset.mem_toFinset.mp hx)).2
  have orbit (x : L) : ∃ σ : L ≃ₐ[K] L, x ∈ S → σ u = x := by
    by_cases hx : x ∈ S
    · have he : aeval x (minpoly K u) = 0 := by
        rw [← minpoly.eq_of_irreducible hp hu, map_mul, hroot x hx, zero_mul]
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' ha he
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgEquiv.refl, fun h => (hx h).elim⟩
  choose σ hσ using orbit
  let f : L → L := fun x => σ x v
  have hm : Set.MapsTo f S T := by
    intro x _
    apply Multiset.mem_toFinset.mpr
    exact mem_aroots.mpr ⟨hq, by rw [show f x = σ x v from rfl, aeval_algHom_apply, hv, map_zero]⟩
  have hval (x : L) (hx : x ∈ S) : f x ^ N = algebraMap K L c * x ^ k := by
    change (σ x v) ^ N = _
    rw [← map_pow, hpow, map_mul, AlgEquiv.commutes, map_zpow₀, hσ x hx]
  have hc' : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  rw [← hs, card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _z ∈ T, period p := by
      apply sum_le_sum
      intro z _
      apply fiber_bound (period_pos hp)
      intro x hx y hy
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      obtain ⟨hy, ey⟩ := mem_filter.mp hy
      have hxn : x ≠ 0 := by rw [← hσ x hx]; exact (map_ne_zero_iff (σ x) (σ x).injective).mpr hun
      apply same_power hp h0 (hroot x hx) (hroot y hy) hxn _ ht
      apply mul_left_cancel₀ hc'
      rw [← hval x hx, ← hval y hy, ex, ey]
    _ = T.card * period p := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ht'

end PowerDegree
