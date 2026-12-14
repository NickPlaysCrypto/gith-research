import Cutoff
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}
abbrev Items (n : ℕ) := Finset (Fin n)

def permute (e : Equiv.Perm (Fin n)) (A : Items n) := A.map e.toEmbedding

theorem permute_mem (e : Equiv.Perm (Fin n)) (A : Items n) (z : Fin n) :
    z ∈ permute e A ↔ e.symm z ∈ A := mem_map_equiv

theorem permute_back (e : Equiv.Perm (Fin n)) (A : Items n) :
    permute e.symm (permute e A) = A := by
  ext z
  simp [permute_mem]

def rename (e : Equiv.Perm (Fin n)) : Strategy n → Strategy n
  | leaf a => leaf (permute e.symm a)
  | test q l r => test (permute e.symm q) (rename e l) (rename e r)

theorem rename_spec (e : Equiv.Perm (Fin n)) (s : Strategy n) (A : Items n) :
    (rename e s).result A = permute e.symm (s.result (permute e A)) := by
  induction s with
  | leaf => rfl
  | test q l r hl hr =>
    have h : Disjoint (permute e A) q ↔ Disjoint A (permute e.symm q) := by
      rw [← disjoint_map e.symm.toEmbedding]
      change Disjoint (permute e.symm (permute e A)) _ ↔ _
      rw [permute_back]
      rfl
    simp only [rename, result, h, hl, hr]
    split <;> rfl

theorem rename_height (e : Equiv.Perm (Fin n)) (s : Strategy n) :
    (rename e s).height = s.height := by induction s <;> simp_all [rename, height]

def fixOne (x : Fin n) : Strategy n → Strategy n
  | leaf a => leaf (a.erase x)
  | test q l r => if x ∈ q then fixOne x r else test q (fixOne x l) (fixOne x r)

theorem fixOne_spec (x : Fin n) (s : Strategy n) (A : Items n) :
    (fixOne x s).result A = (s.result (insert x A)).erase x := by
  induction s with
  | leaf => rfl
  | test q l r hl hr =>
    by_cases hx : x ∈ q <;> by_cases h : Disjoint A q <;>
      simp [fixOne, result, disjoint_insert_left, hx, h, hl, hr]

theorem fixOne_height (x : Fin n) (s : Strategy n) :
    (fixOne x s).height ≤ s.height := by
  induction s with
  | leaf => exact Nat.le_refl _
  | test q l r hl hr =>
    simp only [fixOne]
    split <;> simp only [height] <;> omega

def Sw (x y : Fin n) := Equiv.swap x y

theorem swap_mem (x y : Fin n) (A : Items n) (z : Fin n) :
    z ∈ permute (Sw x y) A ↔ Equiv.swap x y z ∈ A := by
  rw [permute_mem]
  rfl

/-- In a family of candidates, x and y are interchangeable. When both are
present, one can move x to any other available site. -/
structure Twins (F : Items n → Prop) (x y : Fin n) : Prop where
  exchange : ∀ A, F A → F (permute (Sw x y) A)
  move : ∀ A B, F A → F B → x ∈ A → y ∈ A → ∀ z ∈ B, z ∉ A → F (insert z (A.erase x))

theorem avoids (x y : Fin n) (q A : Items n) (hx : x ∉ q) (hy : y ∉ q) :
    Disjoint (permute (Sw x y) A) q ↔ Disjoint A q := by
  rw [disjoint_comm, disjoint_left, disjoint_comm (a := A), disjoint_left]
  have eq (z : Fin n) (hz : z ∈ q) : z ∈ permute (Sw x y) A ↔ z ∈ A := by
    rw [swap_mem, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)]
  exact ⟨fun h z hz => fun ha => h hz ((eq z hz).mpr ha),
    fun h z hz => fun ha => h hz ((eq z hz).mp ha)⟩

theorem narrow {F : Items n → Prop} {x y : Fin n} (h : Twins F x y) (q : Items n)
    (hx : x ∉ q) (hy : y ∉ q) (b : Prop) :
    Twins (fun A => F A ∧ (Disjoint A q ↔ b)) x y := by
  constructor
  · rintro A ⟨ha,hb⟩
    exact ⟨h.exchange A ha, (avoids x y q A hx hy).trans hb⟩
  · rintro A B ⟨fa,ha⟩ ⟨fb,hb⟩ ax ay z bz az
    refine ⟨h.move A B fa fb ax ay z bz az, ?_⟩
    rw [disjoint_insert_left]
    constructor
    · rintro ⟨_,hd⟩
      apply ha.mp
      apply disjoint_left.mpr
      intro w hw hwq
      exact disjoint_left.mp hd (mem_erase.mpr ⟨by rintro rfl; contradiction, hw⟩) hwq
    · intro p
      exact ⟨disjoint_left.mp (hb.mpr p) bz, Disjoint.mono_left (erase_subset ..) (ha.mpr p)⟩
end GroupCutoff.Strategy
