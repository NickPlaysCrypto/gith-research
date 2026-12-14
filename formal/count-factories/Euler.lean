import DFinite

/-! A direct sparse-support obstruction, independent of the general
zero-one support theorem. Euler derivatives weight coefficients by powers. -/
noncomputable section
namespace CountEuler
open CountDifferential CountDFinite
open scoped Classical

variable {I : Type}

def theta (i : I) := intDer ((MvPowerSeries.X i : S I) • MvPowerSeries.pderiv ℝ i)
def seq (i : I) (f : S I) (n : ℕ) := iter theta f (List.replicate n i)

theorem weight (i : I) (f : S I) (v : I →₀ ℕ) :
    MvPowerSeries.coeff v (theta i f) = (v i : ℝ) * MvPowerSeries.coeff v f := by
  open MvPowerSeries Finset.HasAntidiagonal in
    change coeff v (X i * (pderiv ℝ i f)) = _
    rw [coeff_mul]
    by_cases hv : Finsupp.single i 1 ≤ v
    · obtain ⟨u,rfl⟩ := exists_add_of_le hv
      rw [Finset.sum_eq_single (Finsupp.single i 1,u)]
      · rw [coeff_X,if_pos rfl,one_mul,coeff_pderiv,add_comm u,Finsupp.add_apply,
          Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one]
        ring
      · rintro ⟨a,b⟩ hab hne
        have ha : a ≠ Finsupp.single i 1 := by
          intro ha
          subst a
          have hb : b = u := add_left_cancel (mem_antidiagonal.mp hab)
          exact hne (by rw [hb])
        rw [coeff_X,if_neg ha,zero_mul]
      · exact fun h => (h (mem_antidiagonal.mpr rfl)).elim
    · have he : v i = 0 := by rw [Finsupp.single_le_iff] at hv; omega
      rw [he,Nat.cast_zero,zero_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      have ha : a ≠ Finsupp.single i 1 := by
        rintro rfl
        exact hv ((mem_antidiagonal.mp hab) ▸ le_self_add)
      rw [coeff_X,if_neg ha,zero_mul]

theorem coefficientsSeq (i : I) (f : S I) (v : I →₀ ℕ) (n : ℕ) :
    MvPowerSeries.coeff v (seq i f n) = (v i : ℝ)^n * MvPowerSeries.coeff v f := by
  induction n with
  | zero => simp [seq,iter]
  | succ n ih =>
    rw [show seq i f (n+1) = theta i (seq i f n) by simp [seq,List.replicate_succ,iter],
      weight,ih,pow_succ']
    ring

theorem rankBound {A B K E : Type} [CommRing A] [CommRing B] [Field K] [Field E]
    [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
    [Algebra A B] [Algebra A E] [Algebra K E] [IsScalarTower A B E] [IsScalarTower A K E]
    (L : IntermediateField K E) [FiniteDimensional K L] (v : ℕ → B)
    (hv : ∀ n, algebraMap B E (v n) ∈ L) : ¬LinearIndependent A v := by
  let u : ℕ → L := fun n => ⟨_, hv n⟩
  intro hi
  have li : LinearIndependent K u := by
    apply LinearIndependent.of_comp L.val.toLinearMap
    rw [← LinearIndependent.iff_fractionRing A K]
    exact hi.map' (IsScalarTower.toAlgHom A B E).toLinearMap
      (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective B E))
  exact @not_finite ℕ _ li.finite

theorem dependent (i : I) (f : S I) (h : IsAlgebraic (P I) f) :
    ¬LinearIndependent (P I) (seq i f) := by
  let _ : IsDomain (S I) := NoZeroDivisors.to_isDomain _
  let _ := (embed I).toAlgebra
  let _ := rational I
  let _ := IsScalarTower.of_algebraMap_eq (R := P I) (S := S I) (A := E I) fun _ => rfl
  let _ := IsScalarTower.of_algebraMap_eq (R := P I) (S := K I) (A := E I) fun x =>
    (IsFractionRing.lift_algebraMap (K := K I) (inject I) x).symm
  let d := fun j : I => intDer ((MvPolynomial.X j : P I) • MvPolynomial.pderiv j)
  have agree (j : I) (p : P I) :
      theta j (algebraMap (P I) (S I) p) = algebraMap (P I) (S I) (d j p) := by
    rw [coefficients,coefficients]
    change MvPowerSeries.X j * (MvPowerSeries.pderiv ℝ j (p : S I)) =
      ((MvPolynomial.X j * (MvPolynomial.pderiv j p) : P I) : S I)
    rw [MvPowerSeries.pderiv_coe,MvPolynomial.coe_mul,MvPolynomial.coe_X]
  obtain ⟨L,hl,hw⟩ := CountDifferential.finite (K := K I) (E := E I) d theta agree f h
  exact rankBound L (seq i f) (fun n => hw (List.replicate n i))

end CountEuler
