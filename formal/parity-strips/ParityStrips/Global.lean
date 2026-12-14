import ParityStrips.Gas

/-! A global sum over edge subsets, with no transfer matrices in its definition.
A configuration chooses a vertical edge set and the next seam in each column.
The initial seam is fixed. A nonempty final seam receives weight zero. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips

variable {w n : ℕ} {R : Type} [CommRing R]

abbrev Config (w n : ℕ) := Fin n → Inside w × Mask w
abbrev Rule (w : ℕ) (R : Type) := Mask w → Mask w → Inside w → R

def seam (A : Mask w) (c : Config w n) : Fin (n+1) → Mask w :=
  Fin.cons (α:=fun _ => Mask w) A (fun j => (c j).2)

def score (f : Rule w R) (A : Mask w) (c : Config w n) : R :=
  (∏ i : Fin n, f (seam A c i.castSucc) (c i).2 (c i).1) *
    (if seam A c (Fin.last n) = ∅ then 1 else 0)

def total (f : Rule w R) (n : ℕ) : R := ∑ c : Config w n, score f ∅ c

def matching (a : Fin w → ℤ) : Rule w ℤ := fun A B E =>
  if ∀ i, countAt A B E i ≤ 1 then ∏ i ∈ gaps A B E, a i else 0

def interaction (b : Fin w → Bit) (η : R) : Rule w R := fun A B E =>
  ∏ i, site (b i) η (countAt A B E i)

def prepend (e : Inside w × Mask w) (c : Config w n) : Config w (n+1) :=
  Fin.cons (α:=fun _ => Inside w × Mask w) e c

theorem seam_next (A : Mask w) (e : Inside w × Mask w) (c : Config w n)
    (i : Fin (n+1)) : seam A (prepend e c) i.succ = seam e.2 c i := by
  cases i using Fin.cases <;> simp [seam,prepend]

theorem score_next (f : Rule w R) (A : Mask w) (e : Inside w × Mask w) (c : Config w n) :
    score f A (prepend e c) = f A e.2 e.1 * score f e.2 c := by
  have hz : seam A (prepend e c) (Fin.last (n+1)) = seam e.2 c (Fin.last n) :=
    seam_next A e c (Fin.last n)
  have h0 : seam A (prepend e c) (Fin.castSucc 0) = A := by
    change seam A (prepend e c) 0 = A
    simp [seam]
  rw [score,score,Fin.prod_univ_succ,hz,h0,mul_assoc]
  simp only [Fin.castSucc_succ,seam_next]
  simp [prepend]

theorem enumerate (f : Rule w R) (T : Op (Fin w) R)
    (ht : ∀ v A, T v A = ∑ E : Inside w, ∑ B : Mask w, f A B E * v B)
    (n : ℕ) (A : Mask w) : ∑ c : Config w n, score f A c = (T^n) empty A := by
  induction n generalizing A with
  | zero =>
    have he (c : Config w 0) : seam A c (Fin.last 0) = A := by
      change seam A c 0 = A
      simp [seam]
    rw [Fintype.sum_unique,score,he]
    simp [empty]
  | succ n ih =>
    let e := Fin.consEquiv (n:=n) (fun _ => Inside w × Mask w)
    rw [← Equiv.sum_comp e (score f A),Fintype.sum_prod_type,pow_succ',Module.End.mul_apply,ht]
    change (∑ x : Inside w × Mask w, ∑ c : Config w n, score f A (prepend x c)) = _
    simp only [score_next, ← mul_sum, ih, Fintype.sum_prod_type]

theorem matching_sum (a : Fin w → ℤ) : total (matching a) = partition a := by
  funext n
  exact enumerate (matching a) (column a) (column_formula a) n ∅

theorem gas_sum (b : Fin w → Bit) (η : R) : total (interaction b η) = gas b η := by
  funext n
  exact enumerate (interaction b η) (gasColumn b η) (fun _ _ => rfl) n ∅

end ParityStrips
