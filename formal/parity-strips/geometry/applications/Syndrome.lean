import Mathlib

/-! A one-direction extension of a correctable space. No choice of Pauli basis is needed. -/
noncomputable section
namespace Syndrome
open Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (W L : Submodule K V)

def Correct (X : Submodule K V) : Prop := X ⊓ B.orthogonal L ≤ L

theorem failure_iff (hi : L ≤ B.orthogonal L) (hw : Correct B L W) (v : V) :
    ¬ Correct B L (W ⊔ K ∙ v) ↔ v ∈ W ⊔ B.orthogonal L ∧ v ∉ W ⊔ L := by
  have step : ∀ y ∈ W ⊔ L, y ∈ B.orthogonal L → y ∈ L := by
    intro y h hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp h
    have ha' : a ∈ B.orthogonal L := by
      simpa using (B.orthogonal L).sub_mem hy (hi hb)
    exact L.add_mem (hw ⟨ha, ha'⟩) hb
  constructor
  · intro h
    constructor
    · by_contra hn
      apply h
      intro x hx
      obtain ⟨y, hy, z, hz, he⟩ := mem_sup.mp hx.1
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
      by_cases h0 : c = 0
      · have he' : y = x := by simpa [h0] using he
        exact hw ⟨he' ▸ hy, hx.2⟩
      · have hv : c • v ∈ W ⊔ B.orthogonal L := by
          have ht : x ∈ W ⊔ B.orthogonal L := mem_sup_right hx.2
          have hr := (W ⊔ B.orthogonal L).sub_mem ht (mem_sup_left hy)
          rw [← he] at hr
          simpa using hr
        exact (hn ((W ⊔ B.orthogonal L).smul_mem_iff h0 |>.mp hv)).elim
    · intro hv
      apply h
      have ht : W ⊔ K ∙ v ≤ W ⊔ L := sup_le le_sup_left ((span_singleton_le_iff_mem v _).mpr hv)
      exact fun x hx => step x (ht hx.1) hx.2
  · rintro ⟨h1,h2⟩ h
    obtain ⟨a, ha, b, hb, he⟩ := mem_sup.mp h1
    have ht : b ∈ W ⊔ K ∙ v := by
      have hv : v ∈ W ⊔ K ∙ v := mem_sup_right (mem_span_singleton_self v)
      have hv : a + b ∈ W ⊔ K ∙ v := by simpa only [he] using hv
      simpa using (W ⊔ K ∙ v).sub_mem hv (mem_sup_left ha)
    exact h2 (mem_sup.mpr ⟨a,ha,b,h ⟨ht,hb⟩,he⟩)

variable [Finite K] [FiniteDimensional K V]

omit [Finite K] [FiniteDimensional K V] in
theorem anti {X Y : Submodule K V} (h : X ≤ Y) : B.orthogonal Y ≤ B.orthogonal X :=
  fun _ hy x hx => hy x (h hx)

omit [Finite K] in
theorem shared_sum (hn : B.Nondegenerate) (hr : B.IsRefl)
    (hi : L ≤ B.orthogonal L) (hw : Correct B L W)
    (U : Submodule K V) (hu : U ≤ W) :
    (W ⊔ L) ⊔ B.orthogonal U = (W ⊔ B.orthogonal L) ⊔ B.orthogonal U := by
  let A := L ⊔ B.orthogonal U
  have ha : B.orthogonal A ≤ L := by
    have hx : B.orthogonal A ≤ B.orthogonal (B.orthogonal U) :=
      anti B le_sup_right
    rw [LinearMap.BilinForm.orthogonal_orthogonal hn hr U] at hx
    exact le_trans (le_inf (hx.trans hu) (anti B le_sup_left)) hw
  have hle : B.orthogonal L ≤ A := by
    have ht := anti B ha
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hn hr A] at ht
  rw [sup_assoc,sup_assoc]
  apply congrArg (W ⊔ ·)
  exact le_antisymm (sup_le_sup_right hi _) (sup_le hle le_sup_right)

def size (P : Submodule K V) : ℤ := Nat.card P

omit [Finite K] in
theorem size_eq (P : Submodule K V) :
    size P = (Nat.card K : ℤ) ^ Module.finrank K P := by
  unfold size
  rw [Module.natCard_eq_pow_finrank (K := K) (V := P), Nat.cast_pow]

omit [Finite K] in
theorem size_formula (P R : Submodule K V) :
    size (P ⊔ R) * size (P ⊓ R) = size P * size R := by
  rw [size_eq, size_eq, size_eq, size_eq, ← pow_add, ← pow_add,
    Submodule.finrank_sup_add_finrank_inf_eq]

theorem size_pos (P : Submodule K V) : 0 < size P := by
  rw [size_eq]
  have h := Nat.card_pos (α := K)
  positivity

theorem size_strict {P R : Submodule K V} (h : P < R) : size P < size R := by
  rw [size_eq, size_eq]
  exact_mod_cast Nat.pow_lt_pow_right (Finite.one_lt_card (α := K))
    (Submodule.finrank_lt_finrank_of_lt h)
theorem strict_ratio {a b s r v w : ℤ} (hs : 0 < s) (hb : 0 < b)
    (hw : 0 < w) (hwr : w < r) (hrv : r < v) (hsv : s ≤ v)
    (he : s * a = b * r) :
    b * (r-w) < a * (v-w) := by
  apply lt_of_mul_lt_mul_left _ hs.le
  have hp : 0 < b * ((v-s)*(r-w) + w*(v-r)) :=
    mul_pos hb (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hsv) (sub_nonneg.mpr hwr.le))
      (mul_pos hw (sub_pos.mpr hrv)))
  calc
    s * (b * (r-w)) < s * (b * (r-w)) + b * ((v-s)*(r-w) + w*(v-r)) :=
      lt_add_of_pos_right _ hp
    _ = s * (a * (v-w)) := by linear_combination -(v-w) * he

theorem nested_count {P Q R : Submodule K V}
    (hpq : P < Q) (hwr : W < R) (hrt : R < ⊤) (he : P ⊔ R = Q ⊔ R) :
    (size Q - size P) * (size R - size W) <
    (size (Q ⊓ R) - size (P ⊓ R)) * (size (⊤ : Submodule K V) - size W) := by
  have hst : size (Q ⊔ R) ≤ size (⊤ : Submodule K V) := by
    rcases (show Q ⊔ R ≤ ⊤ from le_top).eq_or_lt with h | h
    · exact le_of_eq (congrArg size h)
    · exact (size_strict h).le
  apply strict_ratio (size_pos (Q ⊔ R)) (sub_pos.mpr (size_strict hpq))
    (size_pos W) (size_strict hwr) (size_strict hrt) hst
  rw [mul_sub, sub_mul, size_formula, ← he, size_formula]

/-- When a positive number of logical symbols remain, extending a correctable W
within the perpendicular of U ≤ W has a strictly greater failure fraction than
extending it in the entire ambient space, provided both strata exist.
The two counts are precisely the set differences identified by failure_iff. -/
theorem extension_bias (hn : B.Nondegenerate) (hr : B.IsRefl)
    (hi : L < B.orthogonal L) (hw : Correct B L W)
    (U : Submodule K V) (hu : U ≤ W) (hwr : W < B.orthogonal U)
    (hrt : B.orthogonal U < ⊤) :
    let P := W ⊔ L
    let Q := W ⊔ B.orthogonal L
    let R := B.orthogonal U
    (size Q - size P) * (size R - size W) <
    (size (Q ⊓ R) - size (P ⊓ R)) * (size (⊤ : Submodule K V) - size W) := by
  have hpq : W ⊔ L < W ⊔ B.orthogonal L := by
    refine lt_of_le_not_ge (sup_le_sup_left hi.le _) ?_
    intro h
    apply hi.not_ge
    intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup.mp (h (mem_sup_right hx))
    have ha' : a ∈ B.orthogonal L := by
      have hh := (B.orthogonal L).sub_mem hx (hi.le hb)
      rw [← he] at hh
      simpa using hh
    rw [← he]
    exact L.add_mem (hw ⟨ha,ha'⟩) hb
  exact nested_count W hpq hwr hrt (shared_sum B W L hn hr hi.le hw U hu)
end Syndrome
