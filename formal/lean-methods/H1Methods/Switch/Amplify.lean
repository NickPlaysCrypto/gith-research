import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative amplification by diagonal powers

A fixed obstruction at every positive power yields a linear bound in the
defect. The permutation calculation counts the agreement locus on the full
Cartesian power, including tuples with repeated coordinates.
-/

namespace Switch.Amplify

variable {m ε δ : ℝ}

/-- Choose a positive integer just beyond the logarithmic threshold. -/
theorem threshold (hm : 0 < m) (hm1 : m ≤ 1) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ k : ℕ, 0 < k ∧ (1-m)^k < δ ∧ (k : ℝ)*m ≤ m - Real.log δ := by
  let t := -Real.log δ / m
  have ht : 0 ≤ t :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hd.le hd1.le)) hm.le
  let k := ⌊t⌋₊ + 1
  have hlt : -Real.log δ < (k : ℝ) * m := by
    apply (div_lt_iff₀ hm).mp
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have hle : (⌊t⌋₊ : ℝ) * m ≤ -Real.log δ := (le_div_iff₀ hm).mp (Nat.floor_le ht)
  refine ⟨k, Nat.succ_pos _, ?_, ?_⟩
  · calc
      (1-m)^k ≤ (Real.exp (-m))^k := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hm1) _ k
        linarith [Real.add_one_le_exp (-m)]
      _ = Real.exp ((k : ℝ)*(-m)) := (Real.exp_nat_mul _ _).symm
      _ < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by linarith)
      _ = δ := Real.exp_log hd
  · simp only [k, Nat.cast_add, Nat.cast_one]
    linarith

/-- A sharper implicit bound retaining the factor `m` in the rounding term. -/
theorem implicit_bound (hm : 0 ≤ m) (hm1 : m ≤ 1) (he : 0 ≤ ε)
    (hd : 0 < δ) (hd1 : δ < 1)
    (h : ∀ k : ℕ, 0 < k → δ ≤ (k : ℝ)*ε ∨ δ ≤ (1-m)^k) :
    δ*m ≤ ε*(m - Real.log δ) := by
  rcases hm.eq_or_lt with h0 | hp
  · rw [← h0, mul_zero]
    exact mul_nonneg he (sub_nonneg.mpr (Real.log_nonpos hd.le hd1.le))
  obtain ⟨k,hk,hsmall,hsize⟩ := threshold hp hm1 hd hd1
  have hkε := (h k hk).resolve_right (not_le.mpr hsmall)
  calc
    δ*m ≤ (k*ε)*m := mul_le_mul_of_nonneg_right hkε hm
    _ = ε*(k*m) := by ring
    _ ≤ ε*(m - Real.log δ) := mul_le_mul_of_nonneg_left hsize he

/-- The constant grows at most logarithmically beyond the factor 1/δ. -/
theorem log_bound (hm : 0 ≤ m) (hm1 : m ≤ 1) (he : 0 ≤ ε)
    (hd : 0 < δ) (hd1 : δ < 1)
    (h : ∀ k : ℕ, 0 < k → δ ≤ (k : ℝ)*ε ∨ δ ≤ (1-m)^k) :
    m ≤ ε * (1 - Real.log δ) / δ := by
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm m]
  exact (implicit_bound hm hm1 he hd hd1 h).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hm1 _) he)

/-- A convenient rational constant valid uniformly for all defects. -/
theorem bound (hm : 0 ≤ m) (hm1 : m ≤ 1) (he : 0 ≤ ε)
    (hd : 0 < δ) (hd1 : δ < 1)
    (h : ∀ k : ℕ, 0 < k → δ ≤ (k : ℝ)*ε ∨ δ ≤ (1-m)^k) :
    m ≤ ε / δ^2 := by
  have hlog : 1 - Real.log δ ≤ δ⁻¹ := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [Real.log_inv] at hi
    linarith
  calc
    m ≤ ε * (1 - Real.log δ) / δ := log_bound hm hm1 he hd hd1 h
    _ ≤ ε * δ⁻¹ / δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog he) hd.le
    _ = ε / δ^2 := by rw [← div_eq_mul_inv, ← div_mul_eq_div_div, pow_two]

/-- The small-defect form approaches the coefficient `-log δ / δ`. -/
theorem small_bound (hm : 0 ≤ m) (hm1 : m ≤ 1) (he : 0 ≤ ε)
    (hd : 0 < δ) (hd1 : δ < 1) (hes : ε < δ)
    (h : ∀ k : ℕ, 0 < k → δ ≤ (k : ℝ)*ε ∨ δ ≤ (1-m)^k) :
    m ≤ ε * (-Real.log δ) / (δ - ε) := by
  apply (le_div_iff₀ (sub_pos.mpr hes)).mpr
  linarith [implicit_bound hm hm1 he hd hd1 h]

/-- If marked words may vary with the obstruction witness, it suffices
that each moves a fraction at least `a - ε`. -/
theorem marked_bound {W : Type*} {a : ℝ} (mark : W → ℝ) (ha : a ≤ 1)
    (he : 0 ≤ ε) (hd : 0 < δ) (hd1 : δ < 1)
    (hmark : ∀ w, a - ε ≤ mark w) (hmax : ∀ w, mark w ≤ 1)
    (h : ∀ k : ℕ, 0 < k → δ ≤ (k : ℝ)*ε ∨ ∃ w, δ ≤ (1 - mark w)^k) :
    a ≤ ε + ε * (1 - Real.log δ) / δ := by
  have hδ : 0 ≤ ε * (1 - Real.log δ) / δ :=
    div_nonneg (mul_nonneg he (sub_nonneg.mpr
      ((Real.log_nonpos hd.le hd1.le).trans zero_le_one))) hd.le
  by_cases hsmall : a ≤ ε
  · exact hsmall.trans (le_add_of_nonneg_right hδ)
  have hm : 0 ≤ a - ε := sub_nonneg.mpr (le_of_not_ge hsmall)
  have hm1 : a - ε ≤ 1 := (sub_le_self _ he).trans ha
  rw [add_comm, ← sub_le_iff_le_add]
  apply log_bound hm hm1 he hd hd1
  intro k hk
  rcases h k hk with hbad | ⟨w,hw⟩
  · exact Or.inl hbad
  · exact Or.inr (hw.trans
      (pow_le_pow_left₀ (sub_nonneg.mpr (hmax w)) (sub_le_sub_left (hmark w) _) k))

/-! ## Cartesian powers of permutations -/

open Equiv

variable {α : Type*}

/-- The same permutation acts on every coordinate of the Cartesian power. -/
def diagonal (k : ℕ) : Perm α →* Perm (Fin k → α) where
  toFun σ := (Equiv.refl (Fin k)).arrowCongr σ
  map_one' := by ext x i; rfl
  map_mul' := by intros; ext x i; rfl

@[simp] theorem diagonal_apply (k : ℕ) (σ : Perm α) (x : Fin k → α) (i : Fin k) :
    diagonal k σ x i = σ (x i) := rfl

/-- Agreement on every coordinate is equivalent to a tuple of agreements. -/
def agreeEquiv (k : ℕ) (σ τ : Perm α) :
    {x // diagonal k σ x = diagonal k τ x} ≃ (Fin k → {x // σ x = τ x}) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

/-- Normalized Hamming distance. -/
noncomputable def hamming (σ τ : Perm α) : ℝ :=
  1 - (Fintype.card {x // σ x = τ x} : ℝ) / Fintype.card α

noncomputable def move (σ : Perm α) : ℝ := hamming σ 1

theorem hamming_nonneg (σ τ : Perm α) : 0 ≤ hamming σ τ := by
  unfold hamming
  apply sub_nonneg.mpr
  exact div_le_one_of_le₀ (by exact_mod_cast Fintype.card_subtype_le (fun x => σ x = τ x))
    (Nat.cast_nonneg _)

theorem hamming_le_one (σ τ : Perm α) : hamming σ τ ≤ 1 :=
  sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem hamming_diagonal (σ τ : Perm α) (k : ℕ) :
    hamming (diagonal k σ) (diagonal k τ) = 1 - (1 - hamming σ τ)^k := by
  unfold hamming
  rw [Fintype.card_congr (agreeEquiv k σ τ), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow, sub_sub_cancel]

theorem hamming_diagonal_le (σ τ : Perm α) (k : ℕ) :
    hamming (diagonal k σ) (diagonal k τ) ≤ (k : ℝ)*hamming σ τ := by
  rw [hamming_diagonal]
  have h := one_add_mul_le_pow (a := -hamming σ τ) (by linarith [hamming_le_one σ τ]) k
  rw [← sub_eq_add_neg] at h
  linarith

theorem move_diagonal (σ : Perm α) (k : ℕ) :
    move (diagonal k σ) = 1 - (1 - move σ)^k := by
  simpa only [move, map_one] using hamming_diagonal σ 1 k

theorem move_diagonal_le (σ : Perm α) (k : ℕ) :
    move (diagonal k σ) ≤ (k : ℝ)*move σ := by
  simpa only [move, map_one] using hamming_diagonal_le σ 1 k

theorem hamming_eq_fraction [Nonempty α] (σ τ : Perm α) :
    hamming σ τ = (Fintype.card {x // σ x ≠ τ x} : ℝ) / Fintype.card α := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hamming, Fintype.card_subtype_compl (fun x => σ x = τ x),
    Nat.cast_sub (Fintype.card_subtype_le _), sub_div, div_self hc]

theorem move_eq_fraction [Nonempty α] (σ : Perm α) :
    move σ = (Fintype.card {x // σ x ≠ x} : ℝ) / Fintype.card α :=
  hamming_eq_fraction σ 1


/-- Swapping the permutations preserves the agreement locus. -/
theorem hamming_symm (σ τ : Perm α) : hamming σ τ = hamming τ σ := by
  let e : {x // σ x = τ x} ≃ {x // τ x = σ x} :=
    Equiv.subtypeEquiv (Equiv.refl α) fun _ => eq_comm
  rw [hamming, hamming, Fintype.card_congr e]

theorem hamming_left (g σ τ : Perm α) : hamming (g * σ) (g * τ) = hamming σ τ := by
  let e : {x // (g * σ) x = (g * τ) x} ≃ {x // σ x = τ x} :=
    Equiv.subtypeEquiv (Equiv.refl α) fun _ => g.apply_eq_iff_eq
  rw [hamming, hamming, Fintype.card_congr e]

theorem hamming_right (g σ τ : Perm α) : hamming (σ * g) (τ * g) = hamming σ τ := by
  let e : {x // (σ * g) x = (τ * g) x} ≃ {x // σ x = τ x} :=
    Equiv.subtypeEquiv g fun _ => Iff.rfl
  rw [hamming, hamming, Fintype.card_congr e]

theorem move_conj (g σ : Perm α) : move (g⁻¹ * σ * g) = move σ := by
  simpa only [move, mul_one, inv_mul_cancel] using
    (hamming_right g (g⁻¹ * σ) (g⁻¹ * 1)).trans (hamming_left g⁻¹ σ 1)

theorem hamming_move (σ τ : Perm α) : hamming σ τ = move (σ * τ⁻¹) := by
  simpa only [move, mul_inv_cancel] using (hamming_right τ⁻¹ σ τ).symm

variable [Nonempty α]

theorem hamming_self (σ : Perm α) : hamming σ σ = 0 := by
  rw [hamming_eq_fraction, Fintype.card_subtype]
  simp

theorem hamming_tri (σ τ υ : Perm α) :
    hamming σ υ ≤ hamming σ τ + hamming τ υ := by
  rw [hamming_eq_fraction, hamming_eq_fraction, hamming_eq_fraction, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Fintype.card_subtype, ← Nat.cast_add, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_cases h : σ i = τ i
  · exact Or.inr (fun he => hi (h.trans he))
  · exact Or.inl h

/-- The exact Higman relation forces the next move fraction to be at most
twice the current one. Approximation adds the relation defect. -/
theorem next_move {u v : Perm α} {ε : ℝ}
    (h : hamming (u * v * u⁻¹) (v * v) ≤ ε) :
    move v ≤ 2 * move u + ε := by
  have h1 : hamming (u * v * u⁻¹) (v * u⁻¹) = move u := by
    rw [hamming_right, hamming_move, mul_inv_cancel_right]
  have h2 : hamming (v * u⁻¹) v = move u := by
    rw [← hamming_right u, inv_mul_cancel_right, hamming_symm, hamming_move]
    simpa only [inv_inv] using move_conj v⁻¹ u
  calc
    move v = hamming (v * v) v := by rw [hamming_move, mul_inv_cancel_right]
    _ ≤ hamming (v * v) (u * v * u⁻¹) + hamming (u * v * u⁻¹) v :=
      hamming_tri _ _ _
    _ ≤ ε + (hamming (u * v * u⁻¹) (v * u⁻¹) + hamming (v * u⁻¹) v) :=
      add_le_add ((hamming_symm _ _).le.trans h) (hamming_tri _ _ _)
    _ = 2 * move u + ε := by rw [h1, h2]; ring

end Switch.Amplify
