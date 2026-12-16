import Petz_Proof

/- These checks use only the exported statement interface. -/
open Petz Matrix
open scoped ComplexOrder Matrix

-- The coefficient 1/12 in dimension 3 is strictly larger than the tempting
-- dimension-free square (1 - 3/4)^2 = 1/16. The same witness works for every μ.
example :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      PositiveAmpliations F ∧ (∀ A, (F A).trace = A.trace) ∧
      FloorOnStates F (1/4) ∧ ∀ μ : Mix, eta F μ = 1/12 ∧ 1/16 < eta F μ := by
  obtain ⟨F,cp,_,tp,fl,H⟩ := optimal_constant (0 : Fin 3) 1 (by decide) (1/4)
    (by norm_num) (by norm_num)
  refine ⟨F,cp,tp,fl,?_⟩
  intro μ
  rw [H μ]
  norm_num

-- The limiting floor δ=1/d was included in the sharpness statement.
example :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      PositiveAmpliations F ∧ (∀ A, (F A).trace = A.trace) ∧
      FloorOnStates F (1/2) ∧ ∀ μ : Mix, eta F μ = 0 := by
  obtain ⟨F,cp,_,tp,fl,H⟩ := optimal_constant (0 : Fin 2) 1 (by decide) (1/2)
    (by norm_num) (by norm_num)
  refine ⟨F,cp,tp,fl,?_⟩
  intro μ
  rw [H μ]
  norm_num

-- A map may preserve faithfulness on interior inputs and still fail strict
-- contraction. Check the identity map against the actual ratio supremum.
example (μ : Mix) :
    let I : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    (∀ A, A.PosDef → (I A).PosDef) ∧ eta I μ = 1 := by
  intro I
  refine ⟨fun _ h => h, ?_⟩
  have b : (1:ℝ) ∈ upperBounds (ratios I μ) := by
    rintro r (rfl | ⟨R,S,X,e,_,_,nz,rfl⟩)
    · norm_num
    have eq : R = S := by
      cases R
      cases S
      change _ = _ at e
      simp_all only [I, LinearMap.id_apply]
    subst S
    change g μ R X / g μ R X ≤ 1
    rw [div_self (g_pos μ R X nz).ne']
  let R : State (Fin 2) :=
    ⟨dm (fun _ => 1/2), posDef_diagonal_iff.mpr (fun i => by norm_num),
       by simp [dm]⟩
  let X := dm (fun i : Fin 2 => if i = 0 then 1 else -1)
  have hx : X.IsHermitian := by
    unfold Matrix.IsHermitian X dm
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have ht : X.trace = 0 := by simp [X,dm,Fin.sum_univ_two]
  have nz : X ≠ 0 := by
    intro h
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    norm_num [X,dm] at h0
  have a : (1:ℝ) ∈ ratios I μ :=
    Or.inr ⟨R,R,X,rfl,hx,ht,nz,(div_self (g_pos μ R X nz).ne').symm⟩
  exact le_antisymm (csSup_le ⟨1,a⟩ (fun _ h => b h)) (le_csSup ⟨1,b⟩ a)

