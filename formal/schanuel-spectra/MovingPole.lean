import Recovery

/-!
# The two free inputs in x exp(x) = s (x-a)

At the first dependent step any direction fixing the scalar-normalized
coefficients must fix both a and s. Two independent input directions thus
force a nonzero two-by-two minor, for a call of any degree.
-/

noncomputable section

namespace MovingPole

open Polynomial Differential Directional Recovery

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem add_trans {x : L} (hx : Transcendental F x) (c : F) :
    Transcendental F (x + algebraMap F L c) := by
  intro h
  exact hx (by simpa using h.sub (isAlgebraic_algebraMap (A := L) c))

theorem quadratic {x : L} (hx : Transcendental F x) (a s da ds dc : F)
    (ha : a ≠ 0) (hs : s ≠ 0)
    (he : (algebraMap F L s * algebraMap F L dc + algebraMap F L ds) * x *
      (x - algebraMap F L a) - algebraMap F L s * algebraMap F L da * x -
        algebraMap F L s * algebraMap F L a * algebraMap F L dc = 0) :
    da = 0 ∧ ds = 0 := by
  let p : F[X] := C (s * dc + ds) * X * (X - C a) - C (s * da) * X - C (s * a * dc)
  have hp : aeval x p = 0 := by
    simpa only [p, map_sub, map_mul, map_add, aeval_C, aeval_X] using he
  have hz : p = 0 := (transcendental_iff_injective.mp hx) (hp.trans (map_zero _).symm)
  have hz0 := congrArg (eval 0) hz
  simp [p, hs, ha] at hz0
  have hza := congrArg (eval a) hz
  simp [p, hz0, hs, ha] at hza
  have hne : x ≠ 0 := fun h => hx (h.symm ▸ isAlgebraic_zero : IsAlgebraic F x)
  have hxa : x - algebraMap F L a ≠ 0 :=
    sub_ne_zero.mpr fun h => hx (h.symm ▸ isAlgebraic_algebraMap a : IsAlgebraic F x)
  exact ⟨hza, by simpa [hz0, hza, hne, hxa] using he⟩

section

variable [CharZero L] [Differential F] [Differential L] [DifferentialAlgebra F L]

omit [CharZero L] in
theorem fixed_inputs {x u : L} {a s c : F} (hx : Transcendental F x)
    (ha : a ≠ 0) (hs : s ≠ 0) (hu : u′ = u * x′)
    (he : x * u = algebraMap F L s * (x - algebraMap F L a))
    (hz : (x + algebraMap F L c)′ = 0) : a′ = 0 ∧ s′ = 0 := by
  rw [map_add, deriv_algebraMap] at hz
  have hdx := eq_neg_of_add_eq_zero_left hz
  have hd := congrArg Differential.deriv he
  simp only [Derivation.leibniz, map_sub, deriv_algebraMap, hu, hdx, smul_eq_mul] at hd
  apply quadratic hx a s a′ s′ c′ ha hs
  linear_combination -x * hd - (x + 1) * algebraMap F L c′ * he

/-- No restriction on the size, shape or root multiplicity of G. -/
theorem two_inputs {x u v : L} {a s q c : F} {G : F[X][X]}
    (hx : Transcendental F x) (ha : a ≠ 0) (hs : s ≠ 0)
    (hu : u′ = u * x′) (he : x * u = algebraMap F L s * (x - algebraMap F L a))
    (hq : q ≠ 0) (hdq : q′ = 0) (hv : v ≠ 0)
    (hexp : v′ = v * (algebraMap F L q * (x + algebraMap F L c))′)
    (hG : G ≠ 0) (heq : atPair G (algebraMap F L q * (x + algebraMap F L c)) v = 0)
    (hc : ∀ m n : ℕ, ((G.coeff m).coeff n)′ = 0) :
    a′ = 0 ∧ s′ = 0 := by
  have hw := frozen_solution (mul_trans (add_trans hx c) hq) hv hexp hG heq
    (fun m n => by rw [deriv_algebraMap, hc, map_zero])
  rw [Derivation.leibniz, deriv_algebraMap, hdq, map_zero, smul_zero,
    add_zero, smul_eq_mul] at hw
  exact fixed_inputs hx ha hs hu he ((mul_eq_zero.mp hw).resolve_left (by simpa using hq))


end

theorem minor_of_kernel {ι : Type*} (f g : ι → F)
    (h : ∀ r t : F, (∀ i, r * f i + t * g i = 0) → r = 0 ∧ t = 0) :
    ∃ i j, f i * g j - g i * f j ≠ 0 := by
  by_contra! hzero
  have hrow (i : ι) := h (-(g i)) (f i) (fun j => by
    linear_combination hzero i j)
  exact one_ne_zero (h 1 0 (fun i => by simp [(hrow i).2])).1

/-- Genuine two-by-two minor of the coefficient Jacobian, in the coordinates
a,s, for the entire first-dependent call. The preceding field F must be
stable under both coordinate derivations with the indicated extensions. -/
theorem rank_two [CharZero L] {x u v : L} {a s q c : F} {G : F[X][X]}
    (A S : Derivation ℤ F F) (D E : Derivation ℤ L L)
    (hA : ∀ y, D (algebraMap F L y) = algebraMap F L (A y))
    (hS : ∀ y, E (algebraMap F L y) = algebraMap F L (S y))
    (hAa : A a = 1) (hAs : A s = 0) (hSa : S a = 0) (hSs : S s = 1)
    (hx : Transcendental F x) (ha : a ≠ 0) (hs : s ≠ 0)
    (hDu : D u = u * D x) (hEu : E u = u * E x)
    (he : x * u = algebraMap F L s * (x - algebraMap F L a))
    (hq : q ≠ 0) (hAq : A q = 0) (hSq : S q = 0) (hv : v ≠ 0)
    (hDv : D v = v * D (algebraMap F L q * (x + algebraMap F L c)))
    (hEv : E v = v * E (algebraMap F L q * (x + algebraMap F L c)))
    (hG : G ≠ 0) (heq : atPair G (algebraMap F L q * (x + algebraMap F L c)) v = 0) :
    ∃ i j k l : ℕ, A ((G.coeff i).coeff j) * S ((G.coeff k).coeff l) -
      S ((G.coeff i).coeff j) * A ((G.coeff k).coeff l) ≠ 0 := by
  let f := fun i : ℕ × ℕ => (G.coeff i.1).coeff i.2
  suffices hk : ∀ r t : F, (∀ i, r * A (f i) + t * S (f i) = 0) → r = 0 ∧ t = 0 by
    obtain ⟨⟨i, j⟩, ⟨k, l⟩, h⟩ := minor_of_kernel (A ∘ f) (S ∘ f) hk
    exact ⟨i, j, k, l, h⟩
  intro r t hc
  let : Differential F := ⟨r • A + t • S⟩
  let : Differential L := ⟨algebraMap F L r • D + algebraMap F L t • E⟩
  have hF (y : F) : y′ = r * A y + t * S y := rfl
  have hL (y : L) : y′ = algebraMap F L r * D y + algebraMap F L t * E y := rfl
  let : DifferentialAlgebra F L := ⟨fun y => by rw [hL, hF, hA, hS, map_add, map_mul, map_mul]⟩
  have hu : u′ = u * x′ := by rw [hL, hL, hDu, hEu]; ring
  have hd : v′ = v * (algebraMap F L q * (x + algebraMap F L c))′ := by
    rw [hL, hL, hDv, hEv]; ring
  have hr := two_inputs hx ha hs hu he hq (by simp [hF, hAq, hSq]) hv hd hG heq
    (fun m n => hc (m, n))
  simpa [hF, hAa, hAs, hSa, hSs] using hr


/-- The matching single permitted call. The coefficient of Z V is 1. -/
def direct (a s : F) : F[X][X] :=
  C X * X - C (C s * (X - C a))

theorem direct_normalized (a s : F) : ((direct a s).coeff 1).coeff 1 = 1 := by
  simp [direct, coeff_sub, coeff_C]

theorem direct_degree (a s : F) : (direct a s).natDegree = 1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [direct, coeff_sub, coeff_C_mul, coeff_X, coeff_C, h0, Ne.symm h1]
  · apply le_natDegree_of_ne_zero
    intro hz
    have hn := direct_normalized a s
    simp [hz] at hn

theorem direct_eval (a s : F) (x u : L) :
    atPair (direct a s) x u = x * u - algebraMap F L s * (x - algebraMap F L a) := by
  simp [direct, atPair, eval₂_sub, eval₂_mul]

theorem direct_minor (A S : Derivation ℤ F F) {a s : F}
    (hAa : A a = 1) (hAs : A s = 0) (hSa : S a = 0) (hSs : S s = 1) :
    let p := (direct a s).coeff 0
    A (p.coeff 0) * S (p.coeff 1) - S (p.coeff 0) * A (p.coeff 1) = -s := by
  simp [direct, coeff_sub, coeff_C_mul, coeff_C, Derivation.leibniz, hAa, hAs, hSa, hSs]

/-- The gradient of every scalar output of a one-parameter differentiable
factorization is a multiple of a common vector, even after a field extension. -/
theorem excludes_unary {ι : Type*} (f g : ι → F) (i j : ι)
    (hm : f i * g j - g i * f j ≠ 0)
    (r t : L) (b : ι → L)
    (hf : ∀ k, algebraMap F L (f k) = b k * r)
    (hg : ∀ k, algebraMap F L (g k) = b k * t) : False := by
  apply hm
  apply (algebraMap F L).injective
  rw [map_sub, map_mul, map_mul, map_zero, hf, hf, hg, hg]
  ring

end MovingPole
