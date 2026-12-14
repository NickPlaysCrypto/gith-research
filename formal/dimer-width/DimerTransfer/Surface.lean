import DimerTransfer.Boundary

/-! A concrete signed boundary vector for the second cut. The coordinates
are x and z. Each link x -> x+1 has a single four-bit auxiliary group. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer

def slabD {L : ℕ} (I : Masks L) : ℝ :=
  ∏ i ∈ I, if outside i.2 then cCut else 1

def slabM {L : ℕ} : Masks L → ℝ :=
  fillings (fun i => if outside i.2 then aCut else 0) slabEdge

theorem slabD_pos {L : ℕ} (I : Masks L) : 0 < slabD I := by
  refine prod_pos fun i _ => ?_
  split <;> norm_num [cCut]

def increment (z t : Fin 4) : ℝ :=
  if z = t then (if outside z then 112/512 else 777/4096)
  else if consecutive z t then
    (if outside z ∨ outside t then -17/512 else -54/512)
  else if outside z ∧ outside t then 1687/4096 else 1/4096

/-- A signed pair contributes once, at the lower-numbered endpoint. -/
def verticalGroups (A : Face) : ℝ :=
  ∑ f : Fin 4 → Fin 4, if ∀ z, f (f z) = z ∧ (z ∉ A → f z = z) then
    ∏ z ∈ A, if z ≤ f z then increment z (f z) else 1
  else 0

def previous {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.val + L - 1) % L, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

def faceGroups {L : ℕ} (I : Masks L) : ℝ :=
  ∑ groups : Fin L → Face, ∏ x : Fin L,
    let a := groups (previous x)
    let b := groups x
    let J := pattern I x
    if Disjoint a b ∧ a ∪ b ⊆ J then
      auxiliary ordinary faceWeight b * verticalGroups (J \ (a ∪ b))
    else 0

def secondVec (L : ℕ) : Masks L → ℝ := splitEnd slabD faceGroups

def firstSum (L n : ℕ) : ℝ :=
  openSum (fun _ => 1) (fillings (fun _ => 0) (planar 1 1)) (firstVec L) n

theorem first_identity (L n : ℕ) : Z L (n+1) = firstSum L n := by
  have he := open_identity (fun _ : Finset (Plane L) => zero_lt_one)
    (fillings (fun _ => 0) (planar 1 1)) (firstVec L) n
  have h : splitEnd (fun _ => 1) (firstVec L) = firstVec L := by
    funext i
    simp [splitEnd]
  rw [h] at he
  exact he

theorem second_identity (L n : ℕ) :
    moment (slabK L) (secondVec L) (n+1) =
      openSum (slabD (L := L)) slabM faceGroups n :=
  open_identity slabD_pos slabM faceGroups n

theorem slab_trace (L n : ℕ) :
    periodic (slabK L) n = periodic (rightK (slabD (L := L)) slabM) n :=
  trace_conjugate slabD_pos slabM n

end DimerTransfer
