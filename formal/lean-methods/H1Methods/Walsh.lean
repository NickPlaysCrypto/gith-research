import H1Methods.BinaryRows
import H1Methods.FiberKill
import Mathlib.Tactic.Linarith

/-! A binary determinant interval at dyadic block sizes.
The tensor cancellation lemma supplies the orthogonality needed by the digit encoder. -/

namespace H1Methods.Walsh

open Finset Matrix

variable {r : ℕ}

def sign (a b : Bool) : ℤ := if a && b then -1 else 1

def entry (a b : Fin r → Bool) : ℤ := ∏ i, sign (a i) (b i)

theorem signs (a b : Fin r → Bool) : entry a b = 1 ∨ entry a b = -1 := by
  unfold entry
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    unfold sign at *
    split <;> rcases ih with h|h <;> rw [h] <;> decide

theorem orthogonal (a b : Fin r → Bool) :
    ∑ x, entry a x * entry b x = if a=b then (2:ℤ)^r else 0 := by
  by_cases h : a=b
  · subst b
    have he (x : Fin r → Bool) : entry a x * entry a x = 1 := by
      rcases signs a x with ha|ha <;> rw [ha] <;> decide
    simp [he]
  · rw [if_neg h]
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by
      by_contra! he
      exact h (funext he)
    refine FiberKill.contraction (fun i l => sign (a i) l) (fun i l => sign (b i) l)
      (j := j) ?_
    rw [Fintype.sum_bool]
    cases ha : a j <;> cases hb : b j <;> simp_all [sign]

/-- Remove the constant row and column and record the negative signs.
The resulting incidence matrix has the requisite constant Gram error. -/
theorem incidence {n q : ℕ} (hs : n+2 = 2^r) (hq : 2^r = 4*q) :
    ∃ C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, BinaryRows.binary C ∧
      ∀ i j, ∑ t, C i t * C j t = (if i = j then (q : ℤ) else 0) + q := by
  let z : Fin r → Bool := fun _ => false
  let f : Fin (n+2) ≃ (Fin r → Bool) :=
    Fintype.equivOfCardEq (by simp [hs])
  let e := f.trans (Equiv.swap (f 0) z)
  have h0 : e 0 = z := by simp [e]
  let H : Fin (n+2) → Fin (n+2) → ℤ := fun i j => entry (e i) (e j)
  have hr (i : Fin (n+2)) : H i 0 = 1 := by simp [H, h0, z, entry, sign]
  have hc (i : Fin (n+2)) : H 0 i = 1 := by simp [H, h0, z, entry, sign]
  have hh (i j : Fin (n+2)) :
      ∑ t, H i t * H j t = if i=j then 4*(q:ℤ) else 0 := by
    have hw : (2 : ℤ)^r = 4*q := by exact_mod_cast hq
    unfold H
    rw [Equiv.sum_comp e (fun x => entry (e i) x * entry (e j) x),
      orthogonal, hw]
    simp only [e.injective.eq_iff]
  have hs' (i : Fin (n+1)) : ∑ t : Fin (n+1), H i.succ t.succ = -1 := by
    have ha := hh i.succ 0
    rw [Fin.sum_univ_succ] at ha
    simp [hr,hc] at ha
    omega
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => if H i.succ j.succ = 1 then 0 else 1
  have he (i j : Fin (n+1)) : 2*C i j = 1 - H i.succ j.succ := by
    have : H i.succ j.succ = 1 ∨ H i.succ j.succ = -1 := signs _ _
    rcases this with h|h <;> simp [C,h]
  refine ⟨C,?_,?_⟩
  · intro i j
    simp only [C, of_apply]
    split <;> simp
  · intro i j
    have ha := hh i.succ j.succ
    rw [Fin.sum_univ_succ, hr, hr] at ha
    simp only [Fin.succ_inj] at ha
    have hb : 4 * (∑ t, C i t * C j t) =
        ∑ t : Fin (n+1), (1 - H i.succ t.succ - H j.succ t.succ +
          H i.succ t.succ * H j.succ t.succ) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      calc
        _ = (2*C i t)*(2*C j t) := by ring
        _ = _ := by rw [he, he]; ring
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hs', hs', sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hn : (n : ℤ)+2 = 4*q := by exact_mod_cast hs.trans hq
    push_cast at hb
    split_ifs at ha ⊢ <;> linarith

theorem expansion {q x : ℕ} (hq : 0 < q) (b : ℕ) (hx : x < q^b) :
    ∃ d : Fin b → ℕ, (∀ i, d i < q) ∧ ∑ i, (q : ℤ)^i.val * d i = x := by
  induction b generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hx
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [he]⟩
  | succ b ih =>
    obtain ⟨d,hd,he⟩ := ih (x := x/q)
      ((Nat.div_lt_iff_lt_mul hq).mpr (by rwa [pow_succ] at hx))
    let f : Fin (b+1) → ℕ := Fin.cons (x%q) d
    refine ⟨f,?_,?_⟩
    · intro i
      exact Fin.cases (Nat.mod_lt x hq) (fun j => by simpa [f] using hd j) i
    · rw [Fin.sum_univ_succ]
      have ht : (∑ i : Fin b, (q:ℤ)^i.succ.val * (f i.succ : ℤ)) =
          (q:ℤ) * (x/q : ℕ) := by
        rw [← he, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp [f, pow_succ', mul_assoc]
      rw [ht]
      change (q:ℤ)^0 * ↑(x%q) + (q:ℤ) * ↑(x/q) = ↑x
      rw [pow_zero, one_mul]
      exact_mod_cast Nat.mod_add_div x q

/-- For a single dyadic block with q = 2^k, all integers below q^(4q−1)
are binary determinants in order 2(4q−1) + 6k + 3. -/
theorem interval (k x : ℕ) (hx : x < (2^k)^(4*2^k-1)) :
    let N := 2*(4*2^k-1)+6*k+3
    ∃ M : Matrix (Fin N) (Fin N) ℤ, BinaryRows.binary M ∧ M.det = ↑x := by
  let n := 4*2^k - 2
  have hp : 0 < 2^k := Nat.two_pow_pos k
  have hs : n+2 = 4*2^k := by unfold n; omega
  have hw : n+1 = 4*2^k-1 := by omega
  have he : 2^(k+2) = 4*2^k := by rw [pow_add, Nat.mul_comm]; rfl
  obtain ⟨C,bc,gram⟩ := incidence (hs.trans he.symm) he
  obtain ⟨d,hd,hdx⟩ := expansion hp (n+1) (x := x) (by rwa [hw])
  have hb := BinaryRows.encode (k := k) (le_refl _) C bc gram d hd
  rw [hdx] at hb
  dsimp only
  rw [← hw]
  exact hb

end H1Methods.Walsh
