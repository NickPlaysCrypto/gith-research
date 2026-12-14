import DimerTransfer.Lattice
import DimerTransfer.Reflection

/-! Longitudinal transfers. Six columns use the right-weighted matrix H.
Four columns form one half of the reflected eight-column transfer. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer

abbrev Masks (r : ℕ) := Finset (Sites r)

variable {r : ℕ}

def pattern (I : Masks r) (y : Fin r) : Face := univ.filter fun z => (y,z) ∈ I

def sectionD (faces : Finset (Fin r)) (I : Masks r) : ℝ :=
  ∏ y : Fin r, if y ∈ faces then faceWeight (pattern I y)
    else ∏ z ∈ pattern I y, ordinary z

lemma sectionD_pos (faces : Finset (Fin r)) (I : Masks r) : 0 < sectionD faces I := by
  refine prod_pos fun y _ => ?_
  split
  · exact face_positive _
  · refine prod_pos fun z _ => ?_
    unfold ordinary
    split <;> norm_num

def surfaceMono (faces : Finset (Fin r)) (i : Sites r) : ℝ :=
  (if outside i.2 then aCut else 0) +
    if i.1 ∈ faces then (if outside i.2 then 112/512 else 777/4096) else 0

def surfaceEdge (faces : Finset (Fin r)) (i j : Sites r) : ℝ :=
  if i.1 = j.1 then
    if i.1 ∈ faces then
      if consecutive i.2 j.2 then
        (if outside i.2 ∨ outside j.2 then 495/512 else 458/512)
      else if outside i.2 ∧ outside j.2 then 1687/4096 else 1/4096
    else if consecutive i.2 j.2 then 1 else 0
  else if consecutive i.1 j.1 ∧ i.2 = j.2 then
    (if outside i.2 then cCut else 1)
  else 0

def sectionM (faces : Finset (Fin r)) :=
  fillings (surfaceMono faces) (surfaceEdge faces)

def six (A B : Masks 6) : ℝ :=
  if Disjoint A B then sectionD {0,5} B * sectionM {0,5} (univ \ (A ∪ B)) else 0

theorem six_nonneg (A B : Masks 6) : 0 ≤ six A B := by
  unfold six
  split
  · apply mul_nonneg (sectionD_pos _ _).le
    apply fillings_nonneg
    intro i
    unfold surfaceMono aCut
    split_ifs <;> norm_num
  · exact le_rfl

/-- The crossing mask selects sites on the last y row of one half. -/
def blocked (S : Face) : Masks 4 :=
  univ.filter fun i => i.1 = 3 ∧ i.2 ∈ S

def seamWeight (S : Face) : ℝ := ∏ z ∈ S, if outside z then cCut else 1

lemma seam_pos (S : Face) : 0 < seamWeight S := by
  refine prod_pos fun z _ => ?_
  split <;> norm_num [cCut]

def halfK (S : Face) (A B : Masks 4) : ℝ :=
  if Disjoint (A ∪ B) (blocked S) then
    slice (sectionD {0}) (fun I => sectionM {0} (I \ blocked S)) A B
  else 0

theorem half_symm (S : Face) : symmetric (halfK S) := by
  intro A B
  unfold halfK
  rw [union_comm A B, slice_symm _ _ A B]

def eight := reflected seamWeight halfK

/-- One step of the two-layer helical ring, in increasing offset order. -/
abbrev Reservation := Fin 13 → Finset Bool

def exchange (q : Finset Bool) : Finset Bool := q.image Bool.not

def gate (X Y : Reservation) (q : Finset Bool) : ℝ :=
  let i := X 0
  let p := Y 12
  let j := X 12
  let A := univ \ (i ∪ p ∪ q)
  if Disjoint i p ∧ Disjoint (i ∪ p) q ∧ Disjoint (exchange q) j ∧
      Y 11 = j ∪ exchange q ∧ ∀ k : Fin 11, Y ⟨k.val, by omega⟩ = X ⟨k.val+1, by omega⟩
  then bCut^p.card * cCut^q.card * (aCut^A.card + if A.card = 2 then 1 else 0)
  else 0

def helix (X Y : Reservation) : ℝ := ∑ q, gate X Y q

theorem helix_nonneg (X Y : Reservation) : 0 ≤ helix X Y := by
  refine sum_nonneg fun q _ => ?_
  simp only [gate, aCut, bCut, cCut]
  split_ifs <;> positivity

theorem six_card : (Fintype.card (Masks 6) : ℝ) = 2^24 := by
  norm_num [Masks, Sites, Fintype.card_finset, Fintype.card_prod]

theorem ring_card : (Fintype.card Reservation : ℝ) = 4^13 := by
  norm_num [Reservation, Fintype.card_fun, Fintype.card_finset]

end DimerTransfer
