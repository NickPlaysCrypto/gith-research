import Isolated

/-! Negative observables on open boxes. An output can be forbidden even when
all of its coordinate-axis restrictions are empty. -/
noncomputable section
namespace CountSparse
open CountLaw CountAxis CountOutput CountFactory CountFormal CountIsolated
open scoped Classical

variable {I J Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ] [Fintype J]

/-- No probability-preserving single-stack implementation of an isolated
label, even if a completely different sample path is allowed. -/
theorem impossible (r : Step Q Γ J) (arm : Q → Γ → Option I) (q : Q ⊕ J) (w : List Γ)
    (a : (I → ℕ) → J) (j : J) (i : I) (gap : gaps i (indicator a j))
    (U : Set (I → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x) :
    ¬∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x) := by
  intro lawful
  obtain ⟨P,hp,he⟩ := CountFormal.pushdown r arm q w j a U hu hne hcube lawful
  exact barrier i _ gap (CountDFinite.algebraic a j P hp he)

omit [Fintype I] [Fintype J] in
theorem support (a : (I → ℕ) → J) (j : J) (v : I →₀ ℕ) :
    MvPowerSeries.coeff v (indicator a j) ≠ 0 ↔ a v = j := by
  by_cases e : a v = j <;> simp [MvPowerSeries.coeff_apply,indicator,pay,e]

omit [Fintype J] in
theorem separated (a : (I → ℕ) → J) (j : J) (i : I) (F : ℕ → I → ℕ)
    (fiber : ∀ v, a v = j ↔ ∃ n, v = F n)
    (far : ∀ B : ℕ, ∃ n, B ≤ F n i ∧ ∀ m, F m i ≤ F n i + B → F n i ≤ F m i + B → m = n) :
    gaps i (indicator a j) := by
  intro B
  obtain ⟨n,hn,he⟩ := far B
  let v := Finsupp.equivFunOnFinite.symm (F n)
  have hv : ⇑v = F n := Finsupp.equivFunOnFinite.apply_symm_apply _
  refine ⟨v,?_,(support a j v).mpr ((fiber _).mpr ⟨n,hv⟩),?_⟩
  · rw [hv];exact hn
  intro t ht near
  obtain ⟨m,hm⟩ := (fiber _).mp ((support a j t).mp ht)
  have hb := near i
  rw [hm,hv] at hb
  have := he m hb.1 hb.2
  exact DFunLike.coe_injective (hm.trans (this ▸ hv.symm))

omit [Fintype I] in
theorem squareGap (F : ℕ → I → ℕ) (i : I) (h : ∀ n, F n i = n^2) (B : ℕ) :
    ∃ n, B ≤ F n i ∧ ∀ m, F m i ≤ F n i + B → F n i ≤ F m i + B → m = n := by
  simp_rw [h]
  refine ⟨B+1,by nlinarith,?_⟩
  intro m h1 h2
  rcases lt_trichotomy m (B+1) with lo|eq|hi
  · have e : m^2 ≤ B^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · exact eq
  · have e : (B+2)^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-- A single label can be one point for each perfect square in one
coordinate. The other coordinates can be arbitrary functions of the index. -/
theorem squares (r : Step Q Γ J) (arm : Q → Γ → Option I) (q : Q ⊕ J) (w : List Γ)
    (a : (I → ℕ) → J) (j : J) (i : I) (F : ℕ → I → ℕ)
    (fiber : ∀ v, a v = j ↔ ∃ n, v = F n) (h : ∀ n, F n i = n^2)
    (U : Set (I → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x) :
    ¬∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x) :=
  impossible r arm q w a j i (separated a j i F fiber (squareGap F i h)) U hu hne hcube

theorem unarySquares (r : Step Q Γ J) (arm : Q → Γ → Option Unit) (q : Q ⊕ J) (w : List Γ)
    (a : (Unit → ℕ) → J) (j : J) (fiber : ∀ v, a v = j ↔ ∃ n : ℕ, v () = n^2)
    (U : Set (Unit → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x) :
    ¬∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x) := by
  apply squares r arm q w a j () (fun n _ => n^2) _ (fun _ => rfl) U hu hne hcube
  intro v
  rw [fiber]
  exact exists_congr fun n => ⟨fun h => by funext u; cases u; exact h, fun h => congrFun h ()⟩

theorem parabola (r : Step Q Γ J) (arm : Q → Γ → Option Bool) (q : Q ⊕ J) (w : List Γ)
    (a : (Bool → ℕ) → J) (j : J) (fiber : ∀ v, a v = j ↔ v true = (v false)^2)
    (U : Set (Bool → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x) :
    ¬∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x) := by
  apply squares r arm q w a j true (fun n b => if b then n^2 else n) _ (fun _ => rfl)
    U hu hne hcube
  intro v
  rw [fiber]
  constructor
  · intro h
    exact ⟨v false,by funext b; cases b <;> simp [h]⟩
  · rintro ⟨n,rfl⟩
    rfl

/-- One point per dyadic scale, for example (2^n,3^n,5^n). -/
theorem powers (r : Step Q Γ J) (arm : Q → Γ → Option I) (q : Q ⊕ J) (w : List Γ)
    (a : (I → ℕ) → J) (j : J) (i : I) (F : ℕ → I → ℕ)
    (fiber : ∀ v, a v = j ↔ ∃ n, v = F n) (h : ∀ n, F n i = 2^n)
    (U : Set (I → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) (hcube : ∀ x ∈ U, cube x) :
    ¬∀ x ∈ U, output r arm x q w j = observe a (pay j) (ht x) := by
  apply impossible r arm q w a j i _ U hu hne hcube
  apply separated a j i F fiber
  simp_rw [h]
  intro B
  have hg : B < 2^B := Nat.lt_two_pow_self
  refine ⟨B+1,by rw [pow_succ]; omega,?_⟩
  intro m h1 h2
  rcases lt_trichotomy m (B+1) with lo|eq|hi
  · have e : 2^m ≤ (2:ℕ)^B := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h2
    omega
  · exact eq
  · have e : 2^(B+2) ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ,pow_succ] at e
    rw [pow_succ] at h1
    omega

end CountSparse
