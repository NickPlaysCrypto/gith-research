import Mathlib

/- Any table, any number of allowed omissions. Scale and offset are real.
The reduction allows parallel rows, singleton components and disconnected sets. -/
namespace RVProjection

variable {n : ℕ}
structure Table (n : ℕ) where
  y : Fin n → ℝ
  v : Fin n → ℝ
  r : Fin n → ℝ

def Fits (d : Table n) (a g : ℝ) (i : Fin n) : Prop :=
  |d.y i - g - a*d.v i| ≤ d.r i

def Can (d : Table n) (k : ℕ) (a : ℝ) : Prop :=
  ∃ (s : Finset (Fin n)) (g : ℝ), k ≤ s.card ∧ ∀ i ∈ s, Fits d a g i

def Pivot (d : Table n) (a : ℝ) (j i : Fin n) : Prop :=
  |(d.y i - d.y j + d.r j) - a*(d.v i - d.v j)| ≤ d.r i

theorem projection (d : Table n) (a : ℝ) {k : ℕ} (pos : 0 < k) :
    Can d k a ↔ ∃ (j : Fin n) (s : Finset (Fin n)), k ≤ s.card ∧
      ∀ i ∈ s, Pivot d a j i := by
  constructor
  · rintro ⟨s,g,hk,h⟩
    obtain ⟨j,hj,hm⟩ := s.exists_max_image (fun i => d.y i - d.r i - a*d.v i)
      (Finset.card_pos.mp (pos.trans_le hk))
    refine ⟨j,s,hk,?_⟩
    intro i hi
    unfold Pivot
    rw [abs_le]
    constructor <;> linarith only [hm i hi,(abs_le.mp (h i hi)).1,(abs_le.mp (h j hj)).2]
  · rintro ⟨j,s,hk,h⟩
    refine ⟨s,d.y j - d.r j - a*d.v j,hk,?_⟩
    intro i hi
    unfold Fits
    rw [show d.y i - (d.y j - d.r j - a*d.v j) - a*d.v i =
      (d.y i - d.y j + d.r j) - a*(d.v i - d.v j) by ring]
    exact h i hi

theorem closed_strip (a b δ r : ℝ) (hd : 0 < δ) :
    |b-a*δ| ≤ r ↔ (b-r)/δ ≤ a ∧ a ≤ (b+r)/δ := by
  rw [abs_le,div_le_iff₀ hd,le_div_iff₀ hd]
  constructor <;> intro h <;> constructor <;> linarith

theorem segment (d : Table n) (i : Fin n) {a g b f t : ℝ}
    (h : Fits d a g i) (k : Fits d b f i) (p : t ∈ Set.Icc (0:ℝ) 1) :
    Fits d ((1-t)*a+t*b) ((1-t)*g+t*f) i := by
  unfold Fits at h k ⊢
  rw [abs_le] at h k ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left k.1 p.1]
  · linarith only [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left k.2 p.1]

/-- With one common all-row solution, every feasible scale connects to it. -/
theorem anchored (d : Table n) {k : ℕ} {a b f t : ℝ} (fit : Can d k a)
    (anchor : ∀ i, Fits d b f i) (p : t ∈ Set.Icc (0:ℝ) 1) :
    Can d k ((1-t)*a+t*b) := by
  obtain ⟨s,g,hk,h⟩ := fit
  exact ⟨s,_,hk,fun i hi => segment d i (h i hi) (anchor i) p⟩

theorem sign_threshold (d : Table n) (k : ℕ) {b f : ℝ} (neg : b < 0)
    (anchor : ∀ i, Fits d b f i) :
    (∃ a, 0 ≤ a ∧ Can d k a) ↔ Can d k 0 := by
  constructor
  · rintro ⟨a,ha,h⟩
    have hd : 0 < a-b := by linarith
    have p : a/(a-b) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    have ht := anchored d h anchor p
    rw [show (1-a/(a-b))*a + a/(a-b)*b = 0 by field_simp; ring] at ht
    exact ht
  · exact fun h => ⟨0,le_rfl,h⟩

/-- A whole interval of excluded scales can be witnessed by an ordered partition.
Within each group the supplied row offset intervals are pairwise disjoint. -/
theorem partition_exclusion (d : Table n) {k : ℕ} {a : ℝ} (group : Fin n → Fin k)
    (apart : ∀ i j, i ≠ j → group i = group j →
      d.r i + d.r j < |(d.y i - d.y j) - a*(d.v i - d.v j)|) :
    ¬ Can d (k+1) a := by
  rintro ⟨s,g,hk,h⟩
  have hi : Set.InjOn group s := by
    intro i ii j jj same
    by_contra ne
    have b := apart i j ne same
    have m : |(d.y i - d.y j) - a*(d.v i - d.v j)| ≤ d.r i + d.r j := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (h i ii),abs_le.mp (h j jj)]
    exact (not_lt_of_ge m) b
  have cnt := Finset.card_le_univ (s.image group)
  rw [Finset.card_image_of_injOn hi, Fintype.card_fin] at cnt
  omega

end RVProjection
