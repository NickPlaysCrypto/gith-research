import H1Methods.Radix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases

/-! Binary determinant synthesis. An auxiliary table multiplies by integer
weights without placing them in the actual matrix. The recursive algorithm
adds three rows per bit using the two copies of the negative input. -/

namespace H1Methods.BinaryRows

open Matrix Finset

variable {I J K L : Type}

def binary (A : Matrix I J ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

/-- A is the term to be *subtracted* in a Schur complement of cost k. -/
def cost (k : ℕ) (A : Matrix I J ℤ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T), Fintype.card T = k ∧
    ∃ (U : Matrix T T ℤ) (X : Matrix I T ℤ) (Y W : Matrix T J ℤ),
    binary U ∧ binary X ∧ binary Y ∧ U.det = 1 ∧ U * W = Y ∧ X * W = A

theorem zero (I J : Type) : cost 0 (0 : Matrix I J ℤ) := by
  refine ⟨Fin 0, inferInstance, inferInstance, rfl, 1, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · simp [binary]
  · simp [binary]
  · exact det_one
  · simp
  · simp

theorem block {A : Matrix I J ℤ} {B : Matrix I K ℤ} {C : Matrix L J ℤ}
    {D : Matrix L K ℤ} (ha : binary A) (hb : binary B) (hc : binary C)
    (hd : binary D) : binary (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact hc i j
  · exact hd i j

theorem plus {k l : ℕ} {A B : Matrix I J ℤ} (ha : cost k A) (hb : cost l B) :
    cost (k+l) (A+B) := by
  obtain ⟨T,ft,dt,ht,U,X,Y,W,bu,bx,by',du,hu,hx⟩ := ha
  obtain ⟨S,fs,ds,hs,V,P,Q,R,bv,bp,bq,dv,hv,hp⟩ := hb
  refine ⟨T ⊕ S, inferInstance, inferInstance, by simp [ht,hs],
    fromBlocks U 0 0 V, fromCols X P, fromRows Y Q, fromRows W R,
    block bu (by simp [binary]) (by simp [binary]) bv, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (j|j)
    · exact bx i j
    · exact bp i j
  · rintro (i|i) j
    · exact by' i j
    · exact bq i j
  · rw [det_fromBlocks_zero₁₂, du, dv, one_mul]
  · simp [fromBlocks_mul_fromRows, hu, hv]
  · rw [fromCols_mul_fromRows, hx, hp]

/-- If the output selector needs a large coefficient, build it with a
second table. The order of the determinants adds. -/
theorem chain [Fintype K] [DecidableEq K] {k : ℕ} {A : Matrix I K ℤ}
    (ha : cost k A) (B : Matrix I K ℤ) (U : Matrix K K ℤ) (Y W : Matrix K J ℤ)
    (hb : binary B) (hu : binary U) (hy : binary Y) (hd : U.det = 1) (he : U*W = Y) :
    cost (k + Fintype.card K) ((B-A)*W) := by
  obtain ⟨T,ft,dt,ht,V,P,Q,R,bv,bp,bq,dv,hv,hp⟩ := ha
  refine ⟨T ⊕ K, inferInstance, inferInstance, by simp [ht],
    fromBlocks V Q 0 U, fromCols P B, fromRows 0 Y, fromRows (-(R*W)) W,
    block bv bq (by simp [binary]) hu, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (j|j)
    · exact bp i j
    · exact hb i j
  · rintro (i|i) j
    · exact Or.inl rfl
    · exact hy i j
  · rw [det_fromBlocks_zero₂₁, dv, hd, one_mul]
  · simp [fromBlocks_mul_fromRows, ← Matrix.mul_assoc, hv, he]
  · rw [fromCols_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, hp, Matrix.sub_mul,
      sub_eq_add_neg, add_comm]

/-- Any rank-one term with a binary right factor and a k-bit left factor
can be added to a determinant at overhead 3k. -/
theorem digits (k : ℕ) (d : I → ℕ) (hd : ∀ i, d i < 2^k)
    (h : J → ℤ) (bh : ∀ j, h j = 0 ∨ h j = 1) :
    cost (3*k) (Matrix.of fun i j => -(d i : ℤ) * h j) := by
  induction k generalizing J d with
  | zero =>
    have he : ∀ i, d i = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hd i))
    simp only [he, Nat.cast_zero, neg_zero, zero_mul, Nat.mul_zero]
    exact zero I J
  | succ k ih =>
    let F : Fin 3 → ℤ := ![0,1,1]
    have hq (i : I) : d i / 2 < 2^k := by
      have hh := hd i
      rw [pow_succ] at hh
      omega
    let B : Matrix I (Fin 3) ℤ := Matrix.of fun i j => if j = 1 then ↑(d i % 2) else 0
    let U : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 1,1,0; 1,0,1]
    let Y : Matrix (Fin 3) J ℤ := Matrix.of fun i j => if i = 0 then h j else 0
    let W : Matrix (Fin 3) J ℤ := Matrix.of fun i j => if i = 0 then h j else -h j
    have bb : binary B := by
      intro i j
      simp only [B, Matrix.of_apply]
      split <;> omega
    have bu : binary U := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [U]
    have by' : binary Y := by
      intro i j
      simp only [Y, Matrix.of_apply]
      split
      · exact bh j
      · exact Or.inl rfl
    have du : U.det = 1 := by simp [U, Matrix.det_fin_three]
    have uw : U*W = Y := by
      ext i j
      fin_cases i <;> simp [U,W,Y,Matrix.mul_apply,Fin.sum_univ_succ]
    have ht := chain (ih (fun i => d i / 2) hq F (by unfold F; decide)) B U Y W bb bu by' du uw
    rw [Fintype.card_fin, ← Nat.mul_succ] at ht
    convert ht using 1
    ext i j
    have he : (d i : ℤ) = (↑(d i % 2) : ℤ) + 2 * ↑(d i / 2) := by omega
    simp [Matrix.mul_apply, Fin.sum_univ_succ, W, B, F]
    simp at he
    conv_lhs => rw [he]
    ring

theorem realizes [Fintype I] [DecidableEq I] {k : ℕ} {A : Matrix I I ℤ}
    (ha : cost k A) (Z : Matrix I I ℤ) (hz : binary Z) :
    ∃ M : Matrix (Fin (k+Fintype.card I)) (Fin (k+Fintype.card I)) ℤ,
      binary M ∧ M.det = (Z-A).det := by
  obtain ⟨T,ft,dt,ht,U,X,Y,W,bu,bx,by',du,hu,hx⟩ := ha
  let e : (T ⊕ I) ≃ Fin (k+Fintype.card I) :=
    Fintype.equivFinOfCardEq (by simp [ht])
  refine ⟨(fromBlocks U Y X Z).reindex e e, ?_, ?_⟩
  · intro i j
    exact block bu by' bx hz (e.symm i) (e.symm j)
  · rw [Matrix.det_reindex_self, Radix.eliminate U W Y X Z du hu, hx]

theorem direct [Fintype K] [DecidableEq K] {X : Matrix I K ℤ} {Y : Matrix K J ℤ}
    (bx : binary X) (by' : binary Y) : cost (Fintype.card K) (X*Y) := by
  refine ⟨K, inferInstance, inferInstance, rfl, 1,X,Y,Y,?_,bx,by',det_one,Matrix.one_mul _,rfl⟩
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

/-- A single incidence block. The caller supplies a binary matrix whose Gram
entries are q off the diagonal and 2q on it. All remaining rows, including
the two logarithmic digit tables, are constructed here. -/
theorem encode {n q k : ℕ} (hq : q ≤ 2^k)
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (bc : binary C)
    (gram : ∀ i j, ∑ t, C i t * C j t =
      (if i = j then (q : ℤ) else 0) + q)
    (d : Fin (n+1) → ℕ) (hd : ∀ i, d i < q) :
    let N := 2*(n+1)+6*k+3
    ∃ M : Matrix (Fin N) (Fin N) ℤ, binary M ∧
      M.det = ∑ i, (q : ℤ)^i.val * d i := by
  let Y : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Fin.cases 0 (fun l => C l.castSucc i) j
  let Z : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Fin.cases 0 (fun l => if i = l.succ then 1 else 0) j
  have by' : binary Y := by
    intro i j
    refine Fin.cases (Or.inl rfl) (fun l => ?_) j
    exact bc _ _
  have bz : binary Z := by
    intro i j
    refine Fin.cases (Or.inl rfl) (fun l => ?_) j
    simp only [Z, of_apply, Fin.cases_succ]
    split <;> simp
  let u : Fin (n+1) → ℤ := fun j => if j = 0 then 0 else 1
  let v : Fin (n+1) → ℤ := fun j => if j = 0 then 1 else 0
  have bu : ∀ j, u j = 0 ∨ u j = 1 := by intro j; unfold u; split <;> simp
  have bv : ∀ j, v j = 0 ∨ v j = 1 := by intro j; unfold v; split <;> simp
  have hq' : q < 2^(k+1) := by
    rw [pow_succ]
    have hp : 0 < 2^k := Nat.two_pow_pos k
    omega
  have hb := plus (plus (direct bc by') (digits (k+1) (fun _ => q) (fun _ => hq') u bu))
    (digits k d (fun i => lt_of_lt_of_le (hd i) hq) v bv)
  let A := C*Y + Matrix.of (fun (_ : Fin (n+1)) j => -(q : ℤ) * u j) +
    Matrix.of (fun i j => -(d i : ℤ) * v j)
  have he : Z-A = Radix.companion (fun i => (d i : ℤ)) (fun _ => (q : ℤ)) := by
    ext i j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [Z,A,Y,mul_apply,u,v,Radix.companion]
    · simp [Z,A,Y,mul_apply,u,v,Radix.companion,gram]
  have ht := realizes hb Z bz
  rw [Fintype.card_fin, show n+1+3*(k+1)+3*k+(n+1) = 2*(n+1)+6*k+3 by omega] at ht
  obtain ⟨M,bm,hm⟩ := ht
  refine ⟨M,bm,hm.trans ?_⟩
  change (Z-A).det = _
  rw [he]
  exact Radix.readout _ _ (fun i => (q : ℤ)^i.val) (pow_zero _) (fun j => pow_succ _ _)

end H1Methods.BinaryRows
