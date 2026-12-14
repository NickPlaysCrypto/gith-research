import DimerTransfer.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! Signed auxiliary groups on one face link. All exclusions outside this
link must depend only on the final occupied set. -/
noncomputable section
open Finset
namespace DimerTransfer

variable {α : Type*} [DecidableEq α]

def auxiliary (l : α → ℝ) (D : Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ B ∈ A.powerset, (∏ i ∈ A \ B, -l i) * D B

lemma auxiliary_insert (l : α → ℝ) (D : Finset α → ℝ) {a : α} {A : Finset α}
    (ha : a ∉ A) :
    auxiliary l D (insert a A) =
      auxiliary l (fun B => D (insert a B)) A - l a * auxiliary l D A := by
  unfold auxiliary
  rw [sum_powerset_insert ha, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hb : a ∉ B := fun h => ha ((mem_powerset.mp hB) h)
  have hd : a ∉ A \ B := fun h => ha (mem_sdiff.mp h).1
  rw [insert_sdiff_of_notMem A hb, prod_insert hd, insert_sdiff_insert, sdiff_insert,
      erase_eq_of_notMem hd]
  ring

/-- Signed subset inversion, valid for arbitrary finite patterns and real
weights, including zeros. No division or positivity hypothesis is needed. -/
theorem recover (l : α → ℝ) (D : Finset α → ℝ) (J : Finset α) :
    ∑ A ∈ J.powerset, (∏ i ∈ J \ A, l i) * auxiliary l D A = D J := by
  induction J using Finset.induction_on generalizing D with
  | empty => simp [auxiliary]
  | @insert a J ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    refine Eq.trans ?_ (ih (fun A => D (insert a A)))
    refine sum_congr rfl fun A hA => ?_
    have hb : a ∉ A := fun h => ha ((mem_powerset.mp hA) h)
    have hd : a ∉ J \ A := fun h => ha (mem_sdiff.mp h).1
    rw [insert_sdiff_of_notMem J hb, prod_insert hd, insert_sdiff_insert, sdiff_insert,
        erase_eq_of_notMem hd, auxiliary_insert l D hb]
    ring

/-- Replacing the signed sum at each link commutes with the entire finite
outer sum, even when the masks on different links must be compatible. -/
theorem recover_links {β γ : Type*} (l : α → ℝ) (D : Finset α → ℝ)
    (config : Finset β) (links : Finset γ) (weight : β → ℝ) (mask : β → γ → Finset α) :
    ∑ b ∈ config, weight b * ∏ g ∈ links, (∑ A ∈ (mask b g).powerset,
      (∏ i ∈ mask b g \ A, l i) * auxiliary l D A) =
    ∑ b ∈ config, weight b * ∏ g ∈ links, D (mask b g) := by
  simp only [recover]

abbrev Face := Finset (Fin 4)

def ordinary (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then 1 + 165/1024 else 1

def extra (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then 124/512 else 199/512

/-- Branches are ordered by bit 3 down to bit 0. The empty mask is 1024/1024. -/
def correction (J : Face) : ℝ :=
  (if 3 ∈ J then
    if 2 ∈ J then
      if 1 ∈ J then (if 0 ∈ J then 1341 else 1314) else (if 0 ∈ J then 686 else 1033)
    else
      if 1 ∈ J then (if 0 ∈ J then 686 else 700) else (if 0 ∈ J then 686 else 1271)
   else
    if 2 ∈ J then
      if 1 ∈ J then (if 0 ∈ J then 1314 else 686) else (if 0 ∈ J then 700 else 1184)
    else
      if 1 ∈ J then (if 0 ∈ J then 1033 else 1184) else (if 0 ∈ J then 1271 else 1024)) / 1024

def faceWeight (J : Face) : ℝ := correction J * ∏ i ∈ J, (ordinary i + extra i)

theorem face_positive (J : Face) : 0 < faceWeight J := by
  apply mul_pos
  · unfold correction
    split_ifs <;> norm_num
  · refine prod_pos fun i _ => ?_
    unfold ordinary extra
    split_ifs <;> norm_num

theorem face_recovery (J : Face) :
    ∑ A ∈ J.powerset, (∏ i ∈ J \ A, ordinary i) * auxiliary ordinary faceWeight A =
      faceWeight J := recover ordinary faceWeight J

theorem face_empty : auxiliary ordinary faceWeight ∅ = 1 := by
  norm_num [auxiliary, faceWeight, correction]

theorem face_correlated : faceWeight {0,1} ≠ faceWeight {0} * faceWeight {1} := by
  norm_num [faceWeight, correction, ordinary, extra, prod_insert,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (1 : Fin 4) ≠ 3 by decide]

theorem face_signed : auxiliary ordinary faceWeight {0,1} < 0 := by
  rw [auxiliary_insert ordinary faceWeight (by decide : (0 : Fin 4) ∉ ({1} : Face))]
  simp only [show ({1} : Face) = insert 1 ∅ by rfl,
    auxiliary_insert _ _ (notMem_empty (1 : Fin 4))]
  norm_num [auxiliary, faceWeight, correction, ordinary, extra, prod_insert,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (1 : Fin 4) ≠ 3 by decide]

end DimerTransfer
