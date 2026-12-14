import DimerBounds.Generic

/-! Finite check for the generic bound without a planar product or arithmetic input.
Integer masks encode one planar column. The verifier enumerates all allowed
vertical edges and checks a proposed table of prefix counts and a scaled inverse. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

variable {w n : ℕ}
def openCuts (A : Finset (Fin w)) (p : Plane w n) : Fin (n+1) → Finset (Fin w) :=
  Fin.cons (α := fun _ => Finset (Fin w)) A (fun j => (p j).1)

def ColumnOK (A B : Finset (Fin w)) (D : Finset (Fin (w+1))) : Prop :=
  vac D 0 = 0 ∧ vac D w = 0 ∧ ∀ i : ℕ, i < w →
    vac A i + vac B i + vac D i + vac D (i+1) = 1

def PlanarOpen (A : Finset (Fin w)) (p : Plane w n) : Prop :=
  openCuts A p (Fin.last n) = ∅ ∧
    ∀ j : Fin n, ColumnOK (openCuts A p j.castSucc) (openCuts A p j.succ) (p j).2

def boards (n : ℕ) (A : Finset (Fin w)) : ℝ :=
  ∑ p : Plane w n, if PlanarOpen A p then 1 else 0

lemma boards_initial (A : Finset (Fin w)) :
    boards 0 A = if A = ∅ then 1 else 0 := by
  rw [boards, Fintype.sum_unique]
  have e (p : Plane w 0) : PlanarOpen A p ↔ A = ∅ :=
    ⟨fun h => h.1, fun h => ⟨h, fun j => Fin.elim0 j⟩⟩
  simp [e]

lemma open_cons (A B : Finset (Fin w)) (D : Finset (Fin (w+1))) (p : Plane w n) :
    PlanarOpen A (Fin.cons (α := fun _ => Finset (Fin w) × Finset (Fin (w+1))) (B,D) p) ↔
      ColumnOK A B D ∧ PlanarOpen B p := by
  let q : Plane w (n+1) := Fin.cons (α := fun _ => Finset (Fin w) × Finset (Fin (w+1))) (B,D) p
  have tail (j : Fin (n+1)) : openCuts A q j.succ = openCuts B p j := by
    cases j using Fin.cases <;> simp [openCuts, q]
  change PlanarOpen A q ↔ _
  rw [PlanarOpen, ← Fin.succ_last, tail, Fin.forall_fin_succ, PlanarOpen]
  have hz : openCuts A q (0 : Fin (n+1)).castSucc = A := rfl
  simp only [hz, Fin.castSucc_succ, tail]
  simp only [q, Fin.cons_zero, Fin.cons_succ]
  exact and_left_comm

lemma boards_step (A : Finset (Fin w)) (n : ℕ) :
    boards (n+1) A =
      ∑ B : Finset (Fin w), (∑ D : Finset (Fin (w+1)), if ColumnOK A B D then (1:ℝ) else 0) *
        boards n B := by
  let F (p : Plane w (n+1)) := if PlanarOpen A p then (1:ℝ) else 0
  change (∑ p, F p) = _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) =>
      Finset (Fin w) × Finset (Fin (w+1)))) F, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro B _
  rw [sum_mul, boards]
  apply sum_congr rfl
  intro D _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  change (if PlanarOpen A (Fin.cons (α := fun _ => Finset (Fin w) × Finset (Fin (w+1))) (B,D) p)
    then (1:ℝ) else 0) = _
  rw [open_cons]
  by_cases h : ColumnOK A B D <;> simp [h]

def decode (w a : ℕ) : Finset (Fin w) := univ.filter fun i => a.testBit i.val

lemma decode_bij (w : ℕ) : Function.Bijective (fun a : Fin (2^w) => decode w a.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have e : (⟨i,hi⟩ : Fin w) ∈ decode w a.val ↔ (⟨i,hi⟩ : Fin w) ∈ decode w b.val :=
      Iff.of_eq (congrArg (fun s => (⟨i,hi⟩ : Fin w) ∈ s) he)
    simpa [decode] using e
  have lt : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le lt), Nat.testBit_lt_two_pow (b.isLt.trans_le lt)]

lemma decode_zero (w : ℕ) : decode w 0 = ∅ := by
  ext i
  simp [decode]

lemma mask_sum (w : ℕ) (f : Finset (Fin w) → ℝ) :
    (∑ p, f p) = ∑ i ∈ range (2^w), f (decode w i) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (decode_bij w)) f]
  exact Fin.sum_univ_eq_sum_range (fun i => f (decode w i)) _


/-- Primitive recursions for reducing finite certificates in the Lean kernel. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

lemma total_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, sum_range_succ]

def checkAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => p k && checkAll p k

lemma all_eq (p : ℕ → Bool) (k : ℕ) : checkAll p k = true ↔ ∀ i < k, p i = true := by
  induction k with
  | zero => simp [checkAll]
  | succ k ih =>
    rw [checkAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | e
      · exact h
      exact g i e
    exact fun f => ⟨f k (by omega), fun i hi => f i (by omega)⟩

def digit (a i : ℕ) : ℕ := if a.testBit i then 1 else 0

def valid (w a b d : ℕ) : Bool :=
  (digit d 0 == 0) && (digit d w == 0) &&
    checkAll (fun i => digit a i + digit b i + digit d i + digit d (i+1) == 1) w

lemma digit_eq (a i : ℕ) (hi : i < w) : vac (decode w a) i = (digit a i : ℤ) := by
  simp [vac, decode, hi, digit]

lemma valid_eq (w a b d : ℕ) : valid w a b d = true ↔
    ColumnOK (decode w a) (decode w b) (decode (w+1) d) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, all_eq, ColumnOK, and_assoc]
  rw [digit_eq d 0 (by omega : 0 < w+1), digit_eq d w (by omega : w < w+1)]
  simp only [Nat.cast_eq_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => ?_
  rw [digit_eq a i hi, digit_eq b i hi, digit_eq d i (by omega : i < w+1),
    digit_eq d (i+1) (by omega : i+1 < w+1)]
  norm_cast

def weight (w a b : ℕ) := total (fun d => if valid w a b d then 1 else 0) (2^(w+1))

lemma weight_eq (w a b : ℕ) : (weight w a b : ℝ) =
    ∑ D : Finset (Fin (w+1)), if ColumnOK (decode w a) (decode w b) D then (1:ℝ) else 0 := by
  rw [weight, total_eq, Nat.cast_sum, mask_sum]
  apply sum_congr rfl
  intro d _
  by_cases h : valid w a b d = true
  · simp [h, (valid_eq w a b d).mp h]
  simp [h, mt (valid_eq w a b d).mpr h]

abbrev Table := ℕ → ℕ → ℕ

def validMatrix (w : ℕ) (M : Table) : Bool :=
  checkAll (fun a => checkAll (fun b => M a b == weight w a b) (2^w)) (2^w)

def validRows (w len : ℕ) (M R : Table) : Bool :=
  checkAll (fun a => R 0 a == (if a == 0 then 1 else 0)) (2^w) &&
  checkAll (fun k => checkAll (fun a =>
    R (k+1) a == total (fun b => M a b * R k b) (2^w)) (2^w)) len

theorem computed_count {M R : Table} {len : ℕ}
    (hm : validMatrix w M = true) (hr : validRows w len M R = true) (hn : n ≤ len) :
    planarCount w n = (R n 0 : ℝ) := by
  simp only [validMatrix, all_eq, beq_iff_eq] at hm
  simp only [validRows, Bool.and_eq_true, all_eq, beq_iff_eq] at hr
  have gen (k : ℕ) (hk : k ≤ len) (a : ℕ) (ha : a < 2^w) :
      boards k (decode w a) = (R k a : ℝ) := by
    induction k generalizing a with
    | zero =>
      rw [boards_initial, hr.1 a ha]
      have eq : decode w a = ∅ ↔ a = 0 := by
        constructor
        · intro e
          have he := (decode_bij w).injective (a₁ := ⟨a,ha⟩)
            (a₂ := ⟨0,by positivity⟩) (e.trans (decode_zero w).symm)
          exact congrArg Fin.val he
        rintro rfl
        exact decode_zero w
      simp [eq]
    | succ k ih =>
      rw [boards_step, mask_sum, hr.2 k (by omega) a ha, total_eq, Nat.cast_sum]
      apply sum_congr rfl
      intro b hb
      rw [Nat.cast_mul, hm a ha b (mem_range.mp hb), weight_eq, ih (by omega) b (mem_range.mp hb)]
  have out := gen n hn 0 (by positivity)
  rw [decode_zero] at out
  exact out


def entry (R : Table) (i j : ℕ) : ℕ := (R (2*(i+j)) 0)^2

/-- P - N is a proposed integer right inverse up to the positive scale c. -/
def validInverse (s c : ℕ) (R P N : Table) : Bool :=
  checkAll (fun i => checkAll (fun j =>
    total (fun k => entry R i k * P k j) s ==
      total (fun k => entry R i k * N k j) s + (if i == j then c else 0)) s) s

lemma mul_table (s : ℕ) (R B : Table) (i j : Fin s) :
    ((total (fun k => entry R i.val k * B k j.val) s : ℕ) : ℝ) =
    ∑ k : Fin s, (entry R i.val k.val : ℝ) * (B k.val j.val : ℝ) := by
  rw [total_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  simp

theorem table_minor {M R P N : Table} {s c : ℕ}
    (hm : validMatrix w M = true) (hr : validRows w (4*s) M R = true)
    (hc : 0 < c) (hinv : validInverse s c R P N = true) :
    (evenHankel (partition w 0) s).det ≠ 0 := by
  let H := evenHankel (partition w 0) s
  let B : Matrix (Fin s) (Fin s) ℝ :=
    Matrix.of fun i j => (P i.val j.val : ℝ) - (N i.val j.val : ℝ)
  have hentry (i j : Fin s) : H i j = (entry R i.val j.val : ℝ) := by
    change partition w 0 (2*(i.val+j.val)) = _
    rw [decouple, computed_count hm hr (by have hi := i.isLt; have hj := j.isLt; omega)]
    simp [entry]
  simp only [validInverse, all_eq, beq_iff_eq] at hinv
  have eq : H * B = (c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) := by
    ext i j
    have h := congrArg (Nat.cast : ℕ → ℝ) (hinv i.val i.isLt j.val j.isLt)
    rw [Nat.cast_add, mul_table s R P i j, mul_table s R N i j] at h
    simp only [Matrix.mul_apply, hentry, B, Matrix.of_apply, mul_sub, sum_sub_distrib,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [sub_eq_iff_eq_add']
    simpa [Fin.val_inj] using h
  have hn : (H*B).det ≠ 0 := by
    rw [eq, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by positivity)
  rw [Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

theorem verified_bound {M R P N : Table} {s c : ℕ}
    (hm : validMatrix w M = true) (hr : validRows w (4*s) M R = true)
    (hc : 0 < c) (hinv : validInverse s c R P N = true) : GenericBound w s :=
  generic_of_minor (table_minor hm hr hc hinv)

end DimerStrip
