import DimerParity.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.ZMod

/-!
Lift independent columns from characteristic two via a left inverse modulo two.
Clear one factor q^w per column at activity p/q. The scalar recurrence is used
only over the reals, where the original Gram argument removes every delay.
-/
open Finset Module
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity

theorem lift_cols {I J : Type} [Fintype I] [Fintype J]
    {K : Type} [Field K] [CharP K 2] (M : Matrix I J ℤ)
    (h : LinearIndependent K (M.map (Int.castRingHom K)).col) :
    LinearIndependent ℝ (M.map (Int.castRingHom ℝ)).col := by
  let f := Int.castRingHom (ZMod 2)
  let A := M.map f
  let q : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have ha : LinearIndependent (ZMod 2) A.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have eq : ∑ i, q (c i) • (M.map (Int.castRingHom K)).col i = 0 := by
      funext x
      have hx := congrArg q (congrFun hc x)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, A, f,
        Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply, map_sum, map_mul, map_intCast,
        map_zero] at hx ⊢
      exact hx
    exact q.injective ((Fintype.linearIndependent_iff.mp h _ eq j).trans (map_zero q).symm)
  have hin : Function.Injective (Matrix.toLin' A) := by
    simpa only [Matrix.toLin'_apply, Function.Injective] using Matrix.mulVec_injective_iff.mpr ha
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A) (LinearMap.ker_eq_bot.mpr hin)
  let B := Matrix.toLin'.symm g
  have hb : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simpa [B] using hg
  let C : Matrix J I ℤ := Matrix.of fun i j => (B i j).val
  have hc : C.map f = B := by ext; simp [f,C]
  have hd : (C*M).det ≠ 0 := by
    intro hz
    have hm := congrArg f hz
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hc, hb, Matrix.det_one, map_zero] at hm
    exact one_ne_zero hm
  let l := Int.castRingHom ℝ
  have hr : (C.map l * M.map l).det ≠ 0 := by
    rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hd
  have hi := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hr)
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  apply hi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

variable {K : Type} [Field K] [CharP K 2] {w p q : ℕ}
def cleared (w p q : ℕ) : ℕ → Mask w → ℤ
  | 0 => fun A => if A = ∅ then 1 else 0
  | n+1 => fun A => ∑ B : Mask w, ∑ f : Filling w,
    if Legal A B f then ((p : ℤ)^f.2.card * (q : ℤ)^(w-f.2.card)) * cleared w p q n B else 0

theorem odd_cast (hp : Odd p) : (p : K) = 1 := by
  obtain ⟨k,rfl⟩ := hp
  simp [CharTwo.two_eq_zero]

theorem cleared_char [NeZero w] (hp : Odd p) (hq : Odd q) (n : ℕ) :
    (fun A => (cleared w p q n A : K)) = orbit w empty n := by
  induction n with
  | zero =>
    ext A; simp [cleared, orbit, empty]
  | succ n ih =>
    ext A
    rw [show orbit w (empty : State (Site w) K) (n+1) = col w K (orbit w empty n) by
      simp [orbit, pow_succ'], ← ih, col_apply]
    simp [cleared, odd_cast hp (K := K), odd_cast hq (K := K)]

theorem cleared_real (hq : 0 < q) (n : ℕ) :
    (fun A => (cleared w p q n A : ℝ)) = ((q : ℝ)^w)^n • walk w (p/q : ℝ) n := by
  induction n with
  | zero => ext A; simp [cleared, walk]
  | succ n ih =>
    ext A
    simp only [cleared, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow, Int.cast_zero, walk, step, transfer, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro B _
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro f _
    have h := congrFun ih B
    simp only [Pi.smul_apply, smul_eq_mul] at h
    split_ifs
    · have hle : f.2.card ≤ w := by simpa using card_le_univ f.2
      have he : (q : ℝ)^w = (q : ℝ)^f.2.card * (q : ℝ)^(w-f.2.card) :=
        by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h, pow_succ, he, div_pow]
      have hn : (q : ℝ) ≠ 0 := by positivity
      field_simp
    · simp

theorem rank_le {a : ℝ} (ha : 0 < a) {r N : ℕ} {c : ℕ → ℝ}
    (h : Recurs (partition w a) r N c) :
    finrank ℝ (Submodule.span ℝ (Set.range (walk w a))) ≤ r := by
  rw [partition_eq] at h
  have hz (k : ℕ) : ∀ A, defect w a r c k A = 0 := by
    induction k with
    | zero => exact lift_recurrence ha h
    | succ k ih =>
      rw [← defect_step]; intro A; simp [step, ih]
  let b := fun j : Fin r => walk w a j.val
  let W := Submodule.span ℝ (Set.range b)
  have hv (k : ℕ) : walk w a k ∈ W := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < r
      · exact Submodule.subset_span (Set.mem_range_self (f := b) ⟨k,hk⟩)
      have eq : walk w a k = ∑ i ∈ range r, c i • walk w a (k-r+i) := by
        funext A
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, defect,
          Nat.sub_add_cancel (le_of_not_gt hk)] using sub_eq_zero.mp (hz (k-r) A)
      rw [eq]
      exact W.sum_mem fun i hi => W.smul_mem _ (ih _ (by have := mem_range.mp hi; omega))
  have hsub : Submodule.span ℝ (Set.range (walk w a)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv i
  have hr := finrank_range_le_card (R := ℝ) b
  rw [Fintype.card_fin] at hr
  exact (Submodule.finrank_mono hsub).trans hr

theorem span_bound {a : ℝ} (ha : 0 < a) {r N : ℕ} {c : ℕ → ℝ}
    (h : Recurs (partition w a) r N c) {I : Type} [Fintype I] (n : I → ℕ)
    (l : I → ℝ) (hvi : LinearIndependent ℝ (fun i => l i • walk w a (n i))) :
    Fintype.card I ≤ r := by
  have hsub : Submodule.span ℝ (Set.range (fun i => l i • walk w a (n i))) ≤
      Submodule.span ℝ (Set.range (walk w a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hdim := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hvi] at hdim
  exact hdim.trans (rank_le ha h)

theorem order_of_modes [NeZero w] (hp : Odd p) (hq : Odd q) {s : Finset K}
    (hs : ∀ t ∈ insert 0 s, mode w t) (h0 : 0 ∉ s)
    (G : Finset K) (hn : ∀ g ∈ G, g ≠ 0) (hm : ∀ g ∈ G, g ∈ signs s)
    {r N : ℕ} {c : ℕ → ℝ} (h : Recurs (partition w (p/q : ℝ)) r N c) : 2*G.card ≤ r := by
  let g := G.equivFin.symm
  have hi := independence s hs h0 (fun i => (g i).val) (Subtype.val_injective.comp g.injective)
    (fun i => hn _ (g i).property) (fun i => hm _ (g i).property)
  let M : Matrix (Mask w) (Fin G.card ⊕ Fin G.card) ℤ := Matrix.of fun A j => cleared w p q (times j) A
  have hk : LinearIndependent K (M.map (Int.castRingHom K)).col := by
    convert hi using 1
    funext j
    exact cleared_char hp hq _
  have hp' : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  have hq' : 0 < q := by obtain ⟨k,hk⟩ := hq; omega
  have hr := lift_cols M hk
  have hs' := span_bound (a := (p/q : ℝ)) (by positivity) h (times (n := G.card))
    (fun j => ((q : ℝ)^w)^(times j)) (by
      convert hr using 1
      funext j
      exact (cleared_real hq' _).symm)
  simpa [two_mul] using hs'

end DimerStrip.Parity
