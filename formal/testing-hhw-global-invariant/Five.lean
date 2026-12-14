import Cycles
open Finset
namespace GroupCutoff.Strategy.Global

def red : Finset (Items 4) := {{0,1},{2,3}}
def blue : Finset (Items 4) := {{1,2},{3,0}}

set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem opposite : ∀ P ∈ squareRows.powerset, squareValue P 2 =
    1 + (if Disjoint P red then 1 else 0) + (if Disjoint P blue then 1 else 0) := by
  unfold squareRows
  rw [← insert_empty_eq ({3,0} : Items 4)]
  apply split_rows
  all_goals apply split_rows
  all_goals apply split_rows
  all_goals apply split_rows
  all_goals
    intro P hp
    have eq : P = ∅ := by simpa using hp
    subst P
    decide +kernel

variable {n : ℕ} {F Y : Finset (Items n)} {D : Items n}

def summand (P : Finset (Items 4)) (j : ℕ) :=
  (if j = 1 ∧ P = ∅ then 1 else 0) +
  (if j = 2 then 1 else 0) +
  (if j = 2 ∧ Disjoint P red then 1 else 0) +
  (if j = 2 ∧ Disjoint P blue then 1 else 0) +
  (if j = 3 then 3 else 0)

theorem square_value (P : Finset (Items 4)) (hp : P ∈ squareRows.powerset) (j : ℕ) :
    squareValue P j = summand P j := by
  by_cases h : j = 2
  · subst j
    rw [opposite _ hp]
    simp [summand]
  by_cases u : j = 1
  · subst j; simp [squareValue,summand]
  simp [squareValue,summand,h,u]

/-- Project the exact local minimum onto five ordinary counts. -/
theorem five_cert (P : Items n → Finset (Items 4)) (j : Items n → ℕ)
    (hp : ∀ y ∈ Y, P y ∈ squareRows.powerset)
    (cert : Robust F D Y 1 (fun y => squareValue (P y) (j y))) :
    Cert F (2 * ((∑ y ∈ Y, if j y = 1 ∧ P y = ∅ then 1 else 0) +
      (∑ y ∈ Y, if j y = 2 then 1 else 0) +
      (∑ y ∈ Y, if j y = 2 ∧ Disjoint (P y) red then 1 else 0) +
      (∑ y ∈ Y, if j y = 2 ∧ Disjoint (P y) blue then 1 else 0) +
      (∑ y ∈ Y, if j y = 3 then 3 else 0))) := by
  have e := Cert.fibre cert
  have eq : (∑ y ∈ Y, squareValue (P y) (j y)) =
      ∑ y ∈ Y, summand (P y) (j y) :=
    sum_congr rfl (fun y hy => square_value _ (hp y hy) _)
  rw [eq] at e
  simpa only [summand,sum_add_distrib,pow_one] using e

end GroupCutoff.Strategy.Global
