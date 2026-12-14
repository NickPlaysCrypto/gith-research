import DimerTransfer.Face
import DimerTransfer.Limit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Concrete finite models. The cyclic sum enumerates labelled inter-plane
masks. The final mask must equal the initial one. -/
noncomputable section
open Finset
open scoped Classical
namespace DimerTransfer

variable {ι : Type*}

def chain (K : ι → ι → ℝ) (endVec : ι → ℝ) :
    (n : ℕ) → ι → (Fin n → ι) → ℝ
  | 0, i, _ => endVec i
  | n+1, i, f => K i (f 0) * chain K endVec n (f 0) (fun j => f j.succ)

theorem sum_chain [Fintype ι] (K : ι → ι → ℝ) (v : ι → ℝ) (n : ℕ) (i : ι) :
    ∑ f : Fin n → ι, chain K v n i f = orbit K v n i := by
  induction n generalizing i with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)), Fintype.sum_prod_type,
        orbit, op]
    refine sum_congr rfl fun j _ => ?_
    simp only [chain, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih]

theorem sum_closed [Fintype ι] (K : ι → ι → ℝ) (n : ℕ) :
    (∑ i, ∑ f : Fin n → ι, chain K (basisVec i) n i f) = periodic K n := by
  simp only [sum_chain, periodic]

/-- Involutions pair the covered vertices. Fixed points inside A are monomers.
Those outside A are forced and have weight one. With symmetric nonnegative
edge weights the two square roots on each internal pair restore its weight. -/
def fillings [Fintype ι] (mono : ι → ℝ) (edge : ι → ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ f : ι → ι, if ∀ i, f (f i) = i ∧ (i ∉ A → f i = i) then
    ∏ i ∈ A, if f i = i then mono i else Real.sqrt (edge i (f i))
  else 0

lemma fillings_nonneg [Fintype ι] {mono : ι → ℝ} (h : ∀ i, 0 ≤ mono i)
    (edge : ι → ι → ℝ) (A : Finset ι) : 0 ≤ fillings mono edge A := by
  refine sum_nonneg fun f _ => ?_
  split
  · refine prod_nonneg fun i _ => ?_
    split
    · exact h _
    · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Split the longitudinal mask weight equally across adjacent slices. -/
def slice [Fintype ι] (d m : Finset ι → ℝ) (A B : Finset ι) : ℝ :=
  if Disjoint A B then Real.sqrt (d A * d B) * m (univ \ (A ∪ B)) else 0

lemma slice_symm [Fintype ι] (d m : Finset ι → ℝ) : symmetric (slice d m) := by
  intro A B
  unfold slice
  simp only [disjoint_comm, mul_comm, union_comm]

def aCut : ℝ := 3047/16384
def bCut : ℝ := 1 + 165/1024
def cCut : ℝ := 1 + 1319/8192

abbrev Plane (L : ℕ) := Fin L × Fin L

def adjacent {L : ℕ} (i j : Fin L) : Prop :=
  (i.val+1) % L = j.val ∨ (j.val+1) % L = i.val

def planar {L : ℕ} (b c : ℝ) (i j : Plane L) : ℝ :=
  if i.2 = j.2 ∧ adjacent i.1 j.1 then b
  else if i.1 = j.1 ∧ adjacent i.2 j.2 then c else 0

def planeK (L : ℕ) : Finset (Plane L) → Finset (Plane L) → ℝ :=
  slice (fun _ => 1) (fillings (fun _ => 0) (planar 1 1))

def firstVec (L : ℕ) : Finset (Plane L) → ℝ :=
  fillings (fun _ => aCut) (planar (bCut-1) (cCut-1))

/-- A labelled torus partition sum. Each transition fixes all incoming and
outgoing z dimers and sums the perfect matchings of the remaining planar sites. -/
def torus (L : ℕ) : ℝ :=
  ∑ i, ∑ f : Fin L → Finset (Plane L), chain (planeK L) (basisVec i) L i f

theorem torus_trace (L : ℕ) : torus L = periodic (planeK L) L := sum_closed _ _

def Z (L j : ℕ) : ℝ := moment (planeK L) (firstVec L) j

abbrev Sites (r : ℕ) := Fin r × Fin 4

def outside (z : Fin 4) : Prop := z = 0 ∨ z = 3

def consecutive {r : ℕ} (i j : Fin r) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

def slabEdge {L : ℕ} (i j : Sites L) : ℝ :=
  if i.1 = j.1 ∧ consecutive i.2 j.2 then 1
  else if i.2 = j.2 ∧ adjacent i.1 j.1 then ordinary i.2 else 0

def slabK (L : ℕ) : Finset (Sites L) → Finset (Sites L) → ℝ :=
  slice (fun I => ∏ i ∈ I, if outside i.2 then cCut else 1)
    (fillings (fun i => if outside i.2 then aCut else 0) slabEdge)

theorem first_cut (L n : ℕ) (hL : L = 2*n) (hp : 0 < Z L 2) (hq : 0 < Z L 4) :
    (Z L 4 / Z L 2)^n ≤ torus L := by
  rw [torus_trace, show periodic (planeK L) L = periodic (planeK L) (2*n) from congrArg _ hL]
  exact cut (K := planeK L) (slice_symm _ _) (firstVec L) 1 n (div_pos hq hp).le hp
    (div_mul_cancel₀ _ hp.ne').le

theorem second_cut (L n : ℕ) (hL : L = 2*n) (v : Finset (Sites L) → ℝ)
    (hZ : Z L 4 = periodic (slabK L) L) {R₆ R₈ : ℝ}
    (e₆ : moment (slabK L) v 6 = R₆) (e₈ : moment (slabK L) v 8 = R₈)
    (hp : 0 < R₆) (hq : 0 < R₈) : (R₈ / R₆)^n ≤ Z L 4 := by
  rw [hZ, show periodic (slabK L) L = periodic (slabK L) (2*n) from congrArg _ hL]
  apply cut (K := slabK L) (slice_symm _ _) v 3 n (div_pos hq hp).le
  · exact e₆.symm ▸ hp
  · change R₈ / R₆ * moment _ _ 6 ≤ moment _ _ 8
    rw [e₆, e₈, div_mul_cancel₀ _ hp.ne']

end DimerTransfer
