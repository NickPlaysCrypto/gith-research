import H1Methods.Walsh

/-! Every normalized Hadamard order is usable. No dyadic assumption on the radix. -/
namespace Intervals
open Finset Matrix H1Methods

theorem incidence {n q : ℕ} (hs : n+2 = 4*q)
    (H : Fin (n+2) → Fin (n+2) → ℤ)
    (sg : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hr : ∀ i, H i 0 = 1) (hc : ∀ i, H 0 i = 1)
    (hh : ∀ i j, ∑ t, H i t * H j t = if i=j then 4*(q:ℤ) else 0) :
    ∃ C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, BinaryRows.binary C ∧
      ∀ i j, ∑ t, C i t * C j t = (if i = j then (q : ℤ) else 0) + q := by
  have hs' (i : Fin (n+1)) : ∑ t : Fin (n+1), H i.succ t.succ = -1 := by
    have ha := hh i.succ 0
    rw [Fin.sum_univ_succ] at ha
    simp [hr,hc] at ha
    omega
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => if H i.succ j.succ = 1 then 0 else 1
  have he (i j : Fin (n+1)) : 2*C i j = 1 - H i.succ j.succ := by
    have : H i.succ j.succ = 1 ∨ H i.succ j.succ = -1 := sg _ _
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
    have hn : (n : ℤ)+2 = 4*q := by exact_mod_cast hs
    push_cast at hb
    split_ifs at ha ⊢ <;> linarith

theorem pad {s N : ℕ} (hs : s ≤ N) (A : Matrix (Fin s) (Fin s) ℤ)
    (ha : BinaryRows.binary A) :
    ∃ B : Matrix (Fin N) (Fin N) ℤ, BinaryRows.binary B ∧ B.det = A.det := by
  let e : (Fin s ⊕ Fin (N-s)) ≃ Fin N := Fintype.equivFinOfCardEq (by simp; omega)
  let I : Matrix (Fin (N-s)) (Fin (N-s)) ℤ := 1
  have hi : BinaryRows.binary I := by
    intro i j
    simp only [I, Matrix.one_apply]
    split <;> simp
  refine ⟨(fromBlocks A 0 0 I).reindex e e,?_,?_⟩
  · intro i j
    exact BinaryRows.block ha (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) hi
      (e.symm i) (e.symm j)
  · rw [Matrix.det_reindex_self, det_fromBlocks_zero₂₁, show I = 1 from rfl, det_one, mul_one]

theorem interval {n q k N x : ℕ} (hs : n+2 = 4*q)
    (H : Fin (n+2) → Fin (n+2) → ℤ)
    (sg : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hr : ∀ i, H i 0 = 1) (hc : ∀ i, H 0 i = 1)
    (hh : ∀ i j, ∑ t, H i t * H j t = if i=j then 4*(q:ℤ) else 0)
    (hq : q ≤ 2^k) (budget : 8*q+6*k+1 ≤ N) (hx : x < q^(4*q-1)) :
    ∃ M : Matrix (Fin N) (Fin N) ℤ, BinaryRows.binary M ∧ M.det = ↑x := by
  obtain ⟨C,bc,gram⟩ := incidence hs H sg hr hc hh
  obtain ⟨d,hd,he⟩ := Walsh.expansion (q := q) (by omega) (n+1) (x := x)
    (by rwa [show n+1=4*q-1 by omega])
  obtain ⟨A,ha,h⟩ := BinaryRows.encode hq C bc gram d hd
  obtain ⟨B,hb,h'⟩ := pad (N := N) (by omega) A ha
  exact ⟨B,hb,h'.trans (h.trans he)⟩

/-- Exact balanced case of the determinant ceiling. -/
theorem balanced {l : ℕ} (U X Y W : Matrix (Fin l) (Fin l) ℤ)
    (q : Fin l → ℤ) (hu : U.det = 1) (hy : U*W=Y) (hx : X*W=diagonal q)
    (D : ℤ) (bound : ∀ A : Matrix (Fin l) (Fin l) ℤ, BinaryRows.binary A → |A.det| ≤ D)
    (bx : BinaryRows.binary X) (by' : BinaryRows.binary Y) :
    |∏ i, q i| ≤ D^2 := by
  have h : Y.det = W.det := by rw [← hy, det_mul, hu, one_mul]
  rw [← det_diagonal, ← hx, det_mul, ← h, abs_mul, sq]
  exact mul_le_mul (bound X bx) (bound Y by') (abs_nonneg _) ((abs_nonneg _).trans (bound X bx))

end Intervals

namespace Intervals
open Finset Matrix H1Methods

variable {a b : ℕ}

def mask (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ)
    (s : Finset (Fin a ⊕ Fin b)) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ :=
  Matrix.of fun i j => Sum.elim (fun k => M i (.inl k))
    (fun k => if i ∈ s then M i (.inr k) else 0) j

/-- Laplace expansion indexed by possible supports for the last b columns. -/
theorem expand (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ)
    (S : Finset (Fin a ⊕ Fin b)) (hs : ∀ i ∉ S, ∀ j, M i (.inr j) = 0) :
    M.det = ∑ s ∈ S.powersetCard b, (mask M s).det := by
  simp only [Matrix.det_apply']
  rw [sum_comm (s := S.powersetCard b)]
  refine sum_congr rfl fun σ _ => ?_
  let e : Fin b ↪ Fin a ⊕ Fin b := Function.Embedding.inr.trans σ.toEmbedding
  let A := univ.map e
  have hc : A.card=b := by simp [A]
  have he (s : Finset (Fin a ⊕ Fin b)) (h : ¬A ⊆ s) :
      (∏ i, mask M s (σ i) i)=0 := by
    obtain ⟨x,hx,hn⟩ := not_subset.mp h
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact prod_eq_zero (mem_univ (Sum.inr j)) (if_neg hn)
  rw [sum_eq_single A]
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    cases i with
    | inl i => rfl
    | inr j => exact (if_pos (show e j ∈ A from mem_map.mpr ⟨j,mem_univ _,rfl⟩)).symm
  · intro s h hne
    have hh := (mem_powersetCard.mp h).2
    rw [he s (fun hsub => hne (eq_of_subset_of_card_le hsub (by omega)).symm), mul_zero]
  · intro hn
    have hn' : ¬ A ⊆ S := fun h => hn (mem_powersetCard.mpr ⟨h,hc⟩)
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hn'
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    have hz : mask M A (σ (.inr j)) (.inr j) = 0 := by
      change (if e j ∈ A then M (e j) (.inr j) else 0) = 0
      rw [hs _ hnx]
      simp
    rw [prod_eq_zero (f := fun i => mask M A (σ i) i) (mem_univ _) hz,mul_zero]

def ceiling (r : ℕ) (D : ℤ) : Prop :=
  ∀ M : Matrix (Fin r) (Fin r) ℤ, BinaryRows.binary M → |M.det| ≤ D

theorem masked_le (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ)
    (hm : BinaryRows.binary M) (s : Finset (Fin a ⊕ Fin b)) (hs : s.card=b)
    {A B : ℤ} (ha : ceiling a A) (hb : ceiling b B) :
    |(mask M s).det| ≤ A*B := by
  let f : Fin a ≃ {x // x ∉ s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun x => x ∈ s)]
    simp [hs])
  let g : Fin b ≃ {x // x ∈ s} := Fintype.equivOfCardEq (by simp [hs])
  let e := ((Equiv.sumCongr f g).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl (fun x => x ∈ s))
  let L : Matrix (Fin a) (Fin a) ℤ := Matrix.of fun i j => M (f i) (.inl j)
  let R : Matrix (Fin b) (Fin b) ℤ := Matrix.of fun i j => M (g i) (.inr j)
  let T : Matrix (Fin b) (Fin a) ℤ := Matrix.of fun i j => M (g i) (.inl j)
  have h : (mask M s).submatrix e (Equiv.refl _) = fromBlocks L 0 T R := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact if_neg (f i).property
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact if_pos (g i).property
  have hl := ha L (fun _ _ => hm _ _)
  have hr := hb R (fun _ _ => hm _ _)
  rw [← Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl _) (mask M s),
    h,det_fromBlocks_zero₁₂,abs_mul]
  exact mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)

theorem laplace (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ)
    (hm : BinaryRows.binary M) (S : Finset (Fin a ⊕ Fin b))
    (hs : ∀ i ∉ S, ∀ j, M i (.inr j) = 0)
    {A B : ℤ} (ha : ceiling a A) (hb : ceiling b B) :
    |M.det| ≤ (S.card.choose b:ℤ)*(A*B) := by
  rw [expand M S hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := S.powersetCard b) (fun s h =>
    masked_le M hm s (mem_powersetCard.mp h).2 ha hb)
  rw [sum_const,card_powersetCard,nsmul_eq_mul] at h
  exact h

theorem split_ceiling {s : ℕ} (h : a+b=s) {A B : ℤ} (ha : ceiling a A)
    (hb : ceiling b B) : ceiling s ((s.choose b:ℤ)*(A*B)) := by
  intro M hm
  let e : Fin a ⊕ Fin b ≃ Fin s := Fintype.equivOfCardEq (by simp [h])
  have hl := laplace (M.submatrix e e) (fun i j => hm (e i) (e j)) univ
    (by simp) ha hb
  simpa only [Matrix.det_submatrix_equiv_self, card_univ,Fintype.card_sum,
    Fintype.card_fin,h] using hl

/-- Both minor choices in the capacity bound for rectangular tables.
W is an exact solution of U W = Y. Only the three input blocks must be binary. -/
theorem rectangular {s l : ℕ} (hl : l ≤ s)
    (U : Matrix (Fin s) (Fin s) ℤ) (X : Matrix (Fin l) (Fin s) ℤ)
    (Y W : Matrix (Fin s) (Fin l) ℤ)
    (bu : BinaryRows.binary U) (bx : BinaryRows.binary X) (by' : BinaryRows.binary Y)
    (hu : |U.det| = 1) (hy : U*W=Y)
    {A B : ℤ} (ha : ceiling (s-l) A) (hb : ceiling l B) :
    |(X*W).det| ≤ (s.choose l:ℤ)^2 * B^2 * A := by
  let M := fromBlocks U Y X (0 : Matrix (Fin l) (Fin l) ℤ)
  have hm : BinaryRows.binary M :=
    BinaryRows.block bu by' bx (fun _ _ => Or.inl rfl)
  let S : Finset (Fin s ⊕ Fin l) := univ.map Function.Embedding.inl
  have hs : ∀ i ∉ S, ∀ j, M i (.inr j)=0 := by
    rintro (i|i) hi j
    · exact (hi (mem_map.mpr ⟨i,mem_univ _,rfl⟩)).elim
    · rfl
  have ht := laplace M hm S hs (split_ceiling (s := s) (Nat.sub_add_cancel hl) ha hb) hb
  rw [show S.card=s by simp [S]] at ht
  have he : M * fromBlocks 1 (-W) 0 1 = fromBlocks U 0 X (-(X*W)) := by
    simp [M,fromBlocks_multiply,hy]
  have hh := congrArg Matrix.det he
  rw [det_mul,det_fromBlocks_zero₂₁,det_one,det_one,one_mul,mul_one,det_fromBlocks_zero₁₂] at hh
  have ht' : |M.det| = |(X*W).det| := by
    rw [hh,abs_mul,hu,one_mul,Matrix.det_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [ht'] at ht
  exact ht.trans_eq (by ring)

end Intervals
