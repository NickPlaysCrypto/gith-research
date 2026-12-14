import Euler

/-! A geometric non-sampling test that needs no general support theorem.
Any nonzero coefficient isolated at arbitrarily large scales yields a root
of the same polynomial. This forces an Euler relation to be trivial. -/
noncomputable section
namespace CountIsolated
open CountDFinite CountEuler MvPowerSeries Finset.HasAntidiagonal
open scoped Classical

variable {I : Type} [Fintype I]

def gaps (i : I) (f : S I) : Prop :=
  ∀ B : ℕ, ∃ v : I →₀ ℕ, B ≤ v i ∧ coeff v f ≠ 0 ∧
    ∀ t, coeff t f ≠ 0 → (∀ j, t j ≤ v j + B ∧ v j ≤ t j + B) → t = v

omit [Fintype I] in
theorem isolate (i : I) (f : S I) (u v : I →₀ ℕ) (B : ℕ)
    (hu : ∀ j, u j ≤ B)
    (h : ∀ t, coeff t f ≠ 0 → (∀ j, t j ≤ v j + B ∧ v j ≤ t j + B) → t = v)
    (p : P I) (hp : ∀ w ∈ p.support, ∀ j, w j ≤ B) (n : ℕ) :
    coeff (u+v) (p • seq i f n) =
      MvPolynomial.coeff u p * ((v i : ℝ)^n * coeff v f) := by
  rw [Algebra.smul_def,CountDFinite.coefficients,coeff_mul,Finset.sum_eq_single (u,v)]
  · rw [MvPolynomial.coeff_coe,coefficientsSeq]
  · rintro ⟨w,t⟩ hw he
    rw [MvPolynomial.coeff_coe,coefficientsSeq]
    by_cases en : MvPolynomial.coeff w p = 0
    · rw [en,zero_mul]
    by_cases et : coeff t f = 0
    · rw [et,mul_zero,mul_zero]
    have e : w+t = u+v := mem_antidiagonal.mp hw
    have eq : t = v := by
      apply h t et
      intro j
      have eb := DFunLike.congr_fun e j
      simp only [Finsupp.add_apply] at eb
      have := hp w (MvPolynomial.mem_support_iff.mpr en) j
      have := hu j
      omega
    subst t
    exact (he (Prod.ext (add_right_cancel e) rfl)).elim
  · exact fun hn => (hn (mem_antidiagonal.mpr rfl)).elim

theorem barrier (i : I) (f : S I) (hg : gaps i f) : ¬IsAlgebraic (P I) f := by
  intro alg
  apply dependent i f alg
  rw [linearIndependent_iff']
  intro s p rel k hk
  apply MvPolynomial.ext
  intro u
  let q := ∑ n ∈ s, Polynomial.C (MvPolynomial.coeff u (p n)) * Polynomial.X ^ n
  let T := insert u (s.biUnion (fun n => (p n).support))
  let B := T.sup (fun w => Finset.univ.sup (fun i => w i))
  have bd (w) (hw : w ∈ T) (j : I) : w j ≤ B :=
    (Finset.le_sup (f := fun i => w i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun w => Finset.univ.sup (fun i => w i)) hw)
  have hq : q = 0 := by
    by_contra hne
    obtain ⟨b,hb⟩ := ((Polynomial.finite_setOfPred_isRoot hne).preimage
      (Nat.cast_injective (R := ℝ)).injOn).bddAbove
    obtain ⟨v,hv,non,gap⟩ := hg (B+b+1)
    have hzero := congrArg (coeff (u+v)) rel
    rw [map_sum,coeff_zero] at hzero
    have er : q.eval (v i : ℝ) * coeff v f = 0 := by
      rw [← hzero]
      unfold q
      rw [Polynomial.eval_finsetSum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_assoc]
      symm
      apply isolate i f u v _ _ gap
      · intro w hw j
        have ht : w ∈ T := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n,hn,hw⟩)
        exact (bd w ht j).trans (by omega)
      · intro j
        exact (bd u (Finset.mem_insert_self _ _) j).trans (by omega)
    have root : q.IsRoot (v i : ℝ) := (mul_eq_zero.mp er).resolve_right non
    have : v i ≤ b := hb root
    omega
  have ec := congrArg (fun p => Polynomial.coeff p k) hq
  simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,hk] using ec

end CountIsolated
