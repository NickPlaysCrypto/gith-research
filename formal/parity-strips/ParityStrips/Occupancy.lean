import ParityStrips.Main

/-! A direct formula for a column, summing over exactly its vertical edges.
The unique remaining monomers are the rows of local degree zero. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips
variable {w : ℕ} {R : Type} [CommRing R]
abbrev Mask (w : ℕ) := Finset (Fin w)
abbrev Inside (w : ℕ) := Finset (Fin (w-1))

def hits (E : Inside w) := ∑ e ∈ E, (vertical w e).hit

theorem hits_nonneg (E : Inside w) (i : Fin w) : 0 ≤ hits E i := by
  rw [hits, Finset.sum_apply]
  apply sum_nonneg
  intro e _
  simp only [Wire.hit,Pi.add_apply,δ]
  split_ifs <;> omega

theorem edge_stamp (E : Inside w) (p : Fin w → ℤ) (hp : ∀ i, 0 ≤ p i) :
    (stamp (hits E) * stamp p : Op (Fin w) R) = stamp (hits E + p) := by
  induction E using Finset.induction_on with
  | empty => simp [hits,stamp_zero]
  | @insert e E hn ih =>
    let x := (vertical w e).src
    let y := (vertical w e).dst
    have plus (q : Fin w → ℤ) (hq : ∀ i, 0 ≤ q i) :
        (stamp (δ x + δ y + q) : Op (Fin w) R) = X x * (X y * stamp q) := by
      rw [add_assoc,stamp_inc,stamp_inc _ hq]
      exact fun i => add_nonneg (by unfold δ; split <;> norm_num) (hq i)
    have he : hits (insert e E) = δ x + δ y + hits E := sum_insert hn
    rw [he, plus _ (hits_nonneg E), add_assoc (δ x + δ y), plus,
      mul_assoc, mul_assoc, ih]
    exact fun i => add_nonneg (hits_nonneg E i) (hp i)

theorem site_sum (P : Mask w) : ∑ i ∈ P, δ i = occ P := by
  funext j
  simp [Finset.sum_apply,δ,occ]

theorem column_expansion (a : Fin w → R) (v : State (Fin w) R) (A : Mask w) :
    column a v A = ∑ E : Inside w, ∑ B : Mask w, ∑ P : Mask w,
      if occ B + (hits E + occ P) = occ Aᶜ then (∏ i ∈ P, a i)*v B else 0 := by
  change (fill (vertical w) univ * singles a univ : Op (Fin w) R) v Aᶜ = _
  have step (E : Inside w) (P : Mask w) :
      (stamp (∑ e ∈ E, (vertical w e).hit) * stamp (occ P) : Op (Fin w) R) =
      stamp (hits E + occ P) := edge_stamp E _ (fun i => by unfold occ; split <;> norm_num)
  rw [fill, sum_mul]
  simp only [singles,mul_sum,mul_smul_comm,site_sum,step,
    LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    powerset_univ]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun B P =>
    if occ B + (hits E + occ P) = occ Aᶜ then (∏ i ∈ P, a i)*v B else 0)]
  simp [stamp, mul_sum]

def countAt (A B : Mask w) (E : Inside w) (i : Fin w) :=
  (occ A i + occ B i + hits E i).toNat

def gaps (A B : Mask w) (E : Inside w) :=
  univ.filter (fun i => countAt A B E i = 0)

theorem legal (A B P : Mask w) (E : Inside w) :
    occ B + (hits E + occ P) = occ Aᶜ ↔
      (∀ i, countAt A B E i ≤ 1) ∧ P = gaps A B E := by
  have he (i : Fin w) :
      (occ B i + (hits E i + occ P i) = occ Aᶜ i) ↔
      countAt A B E i ≤ 1 ∧ (i ∈ P ↔ countAt A B E i = 0) := by
    have h := hits_nonneg E i
    simp only [countAt,occ,mem_compl]
    generalize hits E i = x at *
    by_cases h1 : i ∈ P <;> by_cases h2 : i ∈ A <;> by_cases h3 : i ∈ B <;>
      simp [h1,h2,h3] <;> omega
  simp only [funext_iff,Pi.add_apply,he,forall_and]
  rw [Finset.ext_iff]
  simp [gaps]

theorem column_formula (a : Fin w → R) (v : State (Fin w) R) (A : Mask w) :
    column a v A = ∑ E : Inside w, ∑ B : Mask w,
      (if ∀ i, countAt A B E i ≤ 1 then ∏ i ∈ gaps A B E, a i else 0)*v B := by
  rw [column_expansion]
  refine sum_congr rfl fun E _ => sum_congr rfl fun B _ => ?_
  by_cases h : ∀ i, countAt A B E i ≤ 1 <;> simp [legal,h]

end ParityStrips
