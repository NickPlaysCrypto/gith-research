import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

/-!
The two layers are the two dimer coverings. We name a site by its row and
checkerboard colour (layer XOR row parity). Consecutive rows in a single
layer thus have opposite colours. All row indices start at zero.
-/

abbrev Mask (w : ℕ) := Finset (Fin w × Bool)
abbrev Filling (w : ℕ) := Mask (w+1) × Finset (Fin w)

variable {w : ℕ}

/-- Indicator, extended by zero outside the strip. -/
def bit (A : Mask w) (i : ℕ) (b : Bool) : ℤ :=
  if hi : i < w then if (⟨i,hi⟩, b) ∈ A then 1 else 0 else 0

def vac (V : Finset (Fin w)) (i : ℕ) : ℤ :=
  if hi : i < w then if ⟨i,hi⟩ ∈ V then 1 else 0 else 0

/-- A and B record incoming and outgoing horizontal dimers. D at gap i+1
records dimers from (i,b) to (i+1,!b). V joins the layers at a shared vacancy.
Each site is covered exactly once and no dimer exits through a row boundary. -/
def Legal (A B : Mask w) (f : Filling w) : Prop :=
  (∀ b, bit f.1 0 b = 0) ∧ (∀ b, bit f.1 w b = 0) ∧
  ∀ i : ℕ, i < w → ∀ b : Bool,
    bit A i b + bit B i b + bit f.1 i (!b) + bit f.1 (i+1) b + vac f.2 i = 1

/-- Each valid filling has weight a to the number of shared vacancies. -/
def transfer (a : ℝ) (A B : Mask w) : ℝ :=
  ∑ f : Filling w, if Legal A B f then a ^ f.2.card else 0

lemma bit_bounds (A : Mask w) (i : ℕ) (b : Bool) : 0 ≤ bit A i b ∧ bit A i b ≤ 1 := by
  unfold bit
  split_ifs <;> omega

lemma vac_nonneg (V : Finset (Fin w)) (i : ℕ) : 0 ≤ vac V i := by
  unfold vac
  split_ifs <;> omega

@[simp] lemma bit_empty (i : ℕ) (b : Bool) : bit (∅ : Mask w) i b = 0 := by
  simp [bit]

lemma symmetric (a : ℝ) (A B : Mask w) : transfer a A B = transfer a B A := by
  have h (f : Filling w) : Legal A B f ↔ Legal B A f := by
    unfold Legal
    simp only [add_comm (bit A _ _) (bit B _ _)]
  simp only [transfer, h]

variable {a : ℝ}

lemma weight_nonneg (ha : 0 < a) (A B : Mask w) (f : Filling w) :
    0 ≤ (if Legal A B f then a ^ f.2.card else (0 : ℝ)) := by
  split
  · exact (pow_pos ha _).le
  · exact le_rfl

lemma nonneg (ha : 0 < a) (A B : Mask w) : 0 ≤ transfer a A B :=
  sum_nonneg fun f _ => weight_nonneg ha A B f

lemma pos_iff (ha : 0 < a) (A B : Mask w) :
    0 < transfer a A B ↔ ∃ f, Legal A B f := by
  constructor
  · intro hp
    by_contra! hn
    simp [transfer, hn] at hp
  · rintro ⟨f,hf⟩
    refine sum_pos' (fun g _ => weight_nonneg ha A B g) ⟨f, mem_univ _, ?_⟩
    rw [if_pos hf]
    exact pow_pos ha _

lemma complement_pos (ha : 0 < a) (A : Mask w) : 0 < transfer a Aᶜ A := by
  apply (pos_iff ha _ _).2
  refine ⟨(∅, ∅), by simp, by simp, ?_⟩
  intro i hi b
  simp [bit, vac, hi, show i < w+1 by omega]
  split_ifs <;> simp_all

lemma subset_of_pos (ha : 0 < a) {A B : Mask w} (h : 0 < transfer a Aᶜ B) :
    B ⊆ A := by
  obtain ⟨f,_,_,hf⟩ := (pos_iff ha _ _).1 h
  rintro ⟨i,b⟩ hb
  by_contra hn
  have e := hf i i.isLt b
  have h1 : bit Aᶜ i b = 1 := by simp [bit, i.isLt, hn]
  have h2 : bit B i b = 1 := by simp [bit, i.isLt, hb]
  have := vac_nonneg f.2 i
  have := (bit_bounds f.1 i (!b)).1
  have := (bit_bounds f.1 (i.val+1) b).1
  omega

/-- Flux in the first k rows. Internal dimers cancel in pairs. -/
def flux (A : Mask w) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, (bit A i true - bit A i false)

lemma balance {A B : Mask w} {f : Filling w} (h : Legal A B f) (k : ℕ) (hk : k ≤ w) :
    flux A k + flux B k = bit f.1 k false - bit f.1 k true := by
  induction k with
  | zero => simp [flux, h.1]
  | succ k ih =>
    have ht := h.2.2 k hk true
    have hf := h.2.2 k hk false
    specialize ih (by omega)
    simp only [flux, sum_range_succ] at ih ⊢
    simp only [Bool.not_true, Bool.not_false] at ht hf
    omega

def phase : ℕ → Bool
  | 0 => true
  | t+1 => !(phase t)

/-- The outer t rows on each side of the cut carry opposite colours.
The final unpaired row of an odd-width strip is left idle. -/
def front (w t : ℕ) : Mask w :=
  univ.filter fun p => (p.1.val < t ∧ p.2 = phase t) ∨
    (2*(w/2) ≤ p.1.val + t ∧ p.1.val < 2*(w/2) ∧ p.2 = !(phase t))

/-- A single chain of dimers crosses the middle rows from the newly exposed
upper row to the newly exposed lower row. -/
def bridge (w t : ℕ) : Filling w :=
  (univ.filter fun p => t < p.1.val ∧ p.1.val+t < 2*(w/2) ∧ p.2 = phase t,
   univ.filter fun i => 2*(w/2) ≤ i.val)

lemma front_zero (w : ℕ) : front w 0 = ∅ := by
  ext p
  simp [front]
  omega

lemma front_step (ht : t < w/2) :
    Legal (front w t) (front w (t+1)) (bridge w t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    simp [bit, bridge]
  · intro b
    have h : ¬ w+t < 2*(w/2) := by omega
    simp [bit, bridge, h]
  intro i hi b
  have h0 : i < w+1 := by omega
  have h1 : i+1 < w+1 := by omega
  simp only [bit, vac, dif_pos hi, dif_pos h0, dif_pos h1, front, bridge, mem_filter,
    mem_univ, true_and]
  cases e : phase t <;> cases b <;> simp [phase, e] <;> split_ifs <;> omega

lemma front_flux (ht : t ≤ w/2) :
    flux (front w t) (w/2) = if phase t then (t : ℤ) else -(t : ℤ) := by
  have trunc : flux (front w t) (w/2) = flux (front w t) t := by
    symm
    apply sum_subset (range_mono ht)
    intro i hi hn
    rw [mem_range] at hi
    rw [mem_range] at hn
    have h : ¬ 2*(w/2) ≤ i+t := by omega
    simp [bit, front, show i < w by omega, hn, h]
  rw [trunc]
  have form : flux (front w t) t = ∑ _i ∈ range t, (if phase t then (1:ℤ) else -1) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have h : ¬ 2*(w/2) ≤ i+t := by omega
    cases e : phase t <;> simp [bit, front, show i < w by omega, hi, h, e]
  rw [form]
  cases phase t <;> simp

/-- One transfer on the open end of the strip. -/
def step (a : ℝ) (v : Mask w → ℝ) (A : Mask w) : ℝ :=
  ∑ B : Mask w, transfer a A B * v B

/-- Prefix partition sums by exposed mask, starting at the empty left end. -/
def walk (w : ℕ) (a : ℝ) : ℕ → Mask w → ℝ
  | 0 => fun A => if A = ∅ then 1 else 0
  | n+1 => step a (walk w a n)

/-- No exposed sites at either end. -/
def Z (w : ℕ) (a : ℝ) (n : ℕ) : ℝ := walk w a n ∅

lemma walk_nonneg (ha : 0 < a) (n : ℕ) (A : Mask w) : 0 ≤ walk w a n A := by
  induction n generalizing A with
  | zero => simp only [walk]; split <;> simp
  | succ n ih =>
    exact sum_nonneg fun B _ => mul_nonneg (nonneg ha A B) (ih B)

lemma front_pos (ha : 0 < a) (ht : t ≤ w/2) : 0 < walk w a t (front w t) := by
  induction t with
  | zero => simp [walk, front_zero]
  | succ t ih =>
    rw [walk, step]
    refine sum_pos' (fun B _ => mul_nonneg (nonneg ha _ B) (walk_nonneg ha _ B))
      ⟨front w t, mem_univ _, mul_pos ?_ (ih (by omega))⟩
    rw [symmetric]
    exact (pos_iff ha _ _).2 ⟨bridge w t, front_step ht⟩

lemma reach (ha : 0 < a) {n : ℕ} {A : Mask w} (hp : 0 < walk w a n A) :
    -(n : ℤ) ≤ flux A (w/2) ∧ flux A (w/2) ≤ (n : ℤ) := by
  induction n generalizing A with
  | zero =>
    have : A = ∅ := by
      by_contra hn
      simp [walk, hn] at hp
    subst A
    simp [flux]
  | succ n ih =>
    rw [walk, step] at hp
    obtain ⟨B, hb⟩ : ∃ B : Mask w, 0 < transfer a A B * walk w a n B := by
      by_contra! hn
      exact hp.not_ge (sum_nonpos fun B _ => hn B)
    have h1 : 0 < transfer a A B := by
      by_contra! h
      exact hb.not_ge (mul_nonpos_of_nonpos_of_nonneg h (walk_nonneg ha _ _))
    have h2 : 0 < walk w a n B := by
      by_contra! h
      exact hb.not_ge (mul_nonpos_of_nonneg_of_nonpos h1.le h)
    obtain ⟨f,hf⟩ := (pos_iff ha A B).1 h1
    have := balance hf (w/2) (by omega)
    have := bit_bounds f.1 (w/2) false
    have := bit_bounds f.1 (w/2) true
    have := ih h2
    omega

theorem first_arrival (ha : 0 < a) (ht : t ≤ w/2) :
    0 < walk w a t (front w t) ∧ ∀ n < t, walk w a n (front w t) = 0 := by
  refine ⟨front_pos ha ht, ?_⟩
  intro n hn
  apply le_antisymm _ (walk_nonneg ha _ _)
  by_contra! hp
  have h := reach ha hp
  rw [front_flux ht] at h
  split at h <;> omega

/-- A nonzero vector has a smallest-cardinality mask with nonzero coefficient.
The complementary row detects it. -/
lemma step_detects (ha : 0 < a) (v : Mask w → ℝ)
    (hv : ∀ A, step a v A = 0) : ∀ A, v A = 0 := by
  intro X
  by_contra hx
  let S := univ.filter fun A => v A ≠ 0
  have hS (A : Mask w) : A ∈ S ↔ v A ≠ 0 := by simp [S]
  obtain ⟨A,hA,hmin⟩ := exists_min_image S Finset.card ⟨X,(hS X).2 hx⟩
  specialize hv Aᶜ
  unfold step at hv
  rw [sum_eq_single A] at hv
  · exact (mul_ne_zero (complement_pos ha A).ne' ((hS A).1 hA)) hv
  · intro B _ hne
    by_cases ht : transfer a Aᶜ B = 0
    · rw [ht,zero_mul]
    by_cases hb : v B = 0
    · rw [hb,mul_zero]
    have hs := subset_of_pos ha (lt_of_le_of_ne (nonneg ha Aᶜ B) (Ne.symm ht))
    have hl := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs,hne⟩)
    exact False.elim ((hmin B ((hS B).2 hb)).not_gt hl)
  · simp

/-- Scalar product with prefix n. -/
def pair (x y : Mask w → ℝ) : ℝ := ∑ A, x A * y A

lemma symmetric_step (a : ℝ) (x y : Mask w → ℝ) :
    pair (step a x) y = pair x (step a y) := by
  simp only [pair, step, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  rw [symmetric a B A]
  ring

lemma gram (w : ℕ) (a : ℝ) (n k : ℕ) :
    pair (walk w a n) (walk w a k) = Z w a (n+k) := by
  induction n generalizing k with
  | zero =>
    simp [walk, pair, Z]
  | succ n ih =>
    rw [walk, symmetric_step, show step a (walk w a k) = walk w a (k+1) from rfl, ih, Nat.succ_add, Nat.add_succ]

/-- A homogeneous constant-coefficient relation starting at length N. -/
def Recurs (z : ℕ → ℝ) (r N : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n ≥ N, z (n+r) = ∑ i ∈ range r, c i * z (n+i)

def defect (w : ℕ) (a : ℝ) (r : ℕ) (c : ℕ → ℝ) (n : ℕ) (A : Mask w) : ℝ :=
  walk w a (n+r) A - ∑ i ∈ range r, c i * walk w a (n+i) A

lemma defect_step (w : ℕ) (a : ℝ) (r : ℕ) (c : ℕ → ℝ) (n : ℕ) :
    step a (defect w a r c n) = defect w a r c (n+1) := by
  funext A
  simp only [step, defect, mul_sub, mul_sum, sum_sub_distrib, Nat.succ_add, walk]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro B _
  ring

lemma pair_defect (r n : ℕ) (c : ℕ → ℝ) (v : Mask w → ℝ) :
    pair (defect w a r c n) v =
      pair (walk w a (n+r)) v - ∑ i ∈ range r, c i * pair (walk w a (n+i)) v := by
  simp only [pair, defect, sub_mul, sum_mul, mul_sum, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  simp only [mul_assoc]

lemma zero_of_square (x : Mask w → ℝ) (h : pair x x = 0) : ∀ A, x A = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun A => x A * x A)
    (fun A _ => mul_self_nonneg (x A))).1 h
  exact fun A => mul_self_eq_zero.1 (hz A (mem_univ A))

/-- By symmetry a scalar relation valid on a tail lifts to the whole column
vector. Complementary rows then remove every initial transient. -/
theorem lift_recurrence (ha : 0 < a) {r N : ℕ} {c : ℕ → ℝ}
    (h : Recurs (Z w a) r N c) : ∀ A, defect w a r c 0 A = 0 := by
  have orth (k : ℕ) : pair (walk w a k) (defect w a r c N) = 0 := by
    have flip (x y : Mask w → ℝ) : pair x y = pair y x := by
      unfold pair
      exact sum_congr rfl fun A _ => mul_comm _ _
    rw [flip, pair_defect]
    simp only [gram]
    rw [show N+r+k = N+k+r by omega, h (N+k) (by omega)]
    apply sub_eq_zero.mpr
    exact sum_congr rfl fun i _ => by rw [show N+k+i = N+i+k by omega]
  have base : ∀ A, defect w a r c N A = 0 := by
    apply zero_of_square
    rw [pair_defect]
    simp [orth]
  suffices back : ∀ k : ℕ, (∀ A, defect w a r c k A = 0) → ∀ A, defect w a r c 0 A = 0 from
    back N base
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hk
    apply ih
    apply step_detects ha
    rw [defect_step]
    exact hk

/-! Direct enumeration on the entire rectangle, independent of the walk recursion. -/

abbrev Column (w : ℕ) := Mask w × Filling w
abbrev Layout (w n : ℕ) := Fin n → Column w

variable {n : ℕ}

/-- Each physical layer alternates colour between consecutive rows. -/
def colour : ℕ → Bool → Bool
  | 0, l => l
  | i+1, l => !(colour i l)

lemma colour_cover (i : ℕ) (b : Bool) : ∃ l, colour i l = b := by
  induction i generalizing b with
  | zero => exact ⟨b,rfl⟩
  | succ i ih =>
    obtain ⟨l,hl⟩ := ih (!b)
    exact ⟨l, by simp [colour, hl]⟩

/-- Presence of the vertical edge in a fixed layer at gap j. -/
def vertical (f : Filling w) (j : ℕ) (l : Bool) : ℤ := bit f.1 j (!(colour j l))

/-- Horizontal edge sets on all n+1 cuts. A is the incoming left boundary. -/
def cuts (A : Mask w) (q : Layout w n) : Fin (n+1) → Mask w :=
  Fin.cons (α := fun _ => Mask w) A (fun j => (q j).1)

/-- An open right boundary, both row ends closed, and degree one at every
site of each labelled layer, counting a shared vacancy once in each layer.
The same edge variable is read at its two endpoints. -/
def Covered (A : Mask w) (q : Layout w n) : Prop :=
  cuts A q (Fin.last n) = ∅ ∧
  ∀ j : Fin n,
    (∀ l, vertical (q j).2 0 l = 0) ∧
    (∀ l, vertical (q j).2 w l = 0) ∧
    ∀ i : ℕ, i < w → ∀ l : Bool,
      bit (cuts A q j.castSucc) i (colour i l) + bit (cuts A q j.succ) i (colour i l) +
      vertical (q j).2 i l + vertical (q j).2 (i+1) l + vac (q j).2.2 i = 1

def vacancies (q : Layout w n) : ℕ := ∑ j, (q j).2.2.card

/-- The direct sum over all choices of horizontal edges, vertical edges and
shared vacancy sites on a w by n rectangle with open ends. -/
def partition (w : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ q : Layout w n, if Covered ∅ q then a ^ vacancies q else 0

lemma vertical_end (f : Filling w) (i : ℕ) :
    (∀ l, vertical f i l = 0) ↔ (∀ b, bit f.1 i b = 0) := by
  constructor
  · intro h b
    obtain ⟨l,hl⟩ := colour_cover i (!b)
    simpa only [vertical, hl, Bool.not_not] using h l
  · exact fun h l => h _

lemma covered_iff (A : Mask w) (q : Layout w n) :
    Covered A q ↔ cuts A q (Fin.last n) = ∅ ∧
      ∀ j : Fin n, Legal (cuts A q j.castSucc) (q j).1 (q j).2 := by
  unfold Covered Legal
  simp only [vertical_end]
  simp only [cuts, Fin.cons_succ, vertical, colour, Bool.not_not]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  constructor
  · intro h b
    obtain ⟨l,hl⟩ := colour_cover i b
    simpa only [hl] using h l
  · exact fun h l => h _

def prepend (d : Column w) (q : Layout w n) : Layout w (n+1) :=
  Fin.cons (α := fun _ => Column w) d q

lemma cut_tail (A : Mask w) (d : Column w) (q : Layout w n) (j : Fin (n+1)) :
    cuts A (prepend d q) j.succ = cuts d.1 q j := by
  cases j using Fin.cases <;> simp [cuts, prepend]

lemma covered_prepend (A : Mask w) (d : Column w) (q : Layout w n) :
    Covered A (prepend d q) ↔ Legal A d.1 d.2 ∧ Covered d.1 q := by
  rw [covered_iff, covered_iff, ← Fin.succ_last, cut_tail, Fin.forall_fin_succ]
  have c0 : cuts A (prepend d q) (0 : Fin (n+1)).castSucc = A := rfl
  simp only [c0, Fin.castSucc_succ, cut_tail]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ]
  exact and_left_comm

lemma vacancies_prepend (d : Column w) (q : Layout w n) :
    vacancies (prepend d q) = d.2.2.card + vacancies q := by
  unfold vacancies
  rw [Fin.sum_univ_succ]
  simp [prepend]

theorem sum_layouts (w : ℕ) (a : ℝ) (n : ℕ) (A : Mask w) :
    (∑ q : Layout w n, if Covered A q then a ^ vacancies q else 0) = walk w a n A := by
  induction n generalizing A with
  | zero =>
    rw [Fintype.sum_unique]
    have hv (q : Layout w 0) : Covered A q ↔ A = ∅ := by
      rw [covered_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j => Fin.elim0 j⟩⟩
    simp [hv, vacancies, walk]
  | succ n ih =>
    let F (q : Layout w (n+1)) := if Covered A q then a ^ vacancies q else (0 : ℝ)
    change (∑ q, F q) = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Column w)) F,
        Fintype.sum_prod_type, Fintype.sum_prod_type, walk, step]
    apply sum_congr rfl
    intro B _
    rw [transfer, sum_mul, ← ih]
    apply sum_congr rfl
    intro f _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    change (if Covered A (prepend (B,f) q) then a ^ vacancies (prepend (B,f) q) else 0) = _
    rw [covered_prepend, vacancies_prepend, pow_add]
    by_cases hb : Legal A B f <;> by_cases hq : Covered B q <;> simp [hb,hq]

theorem partition_eq (w : ℕ) (a : ℝ) : partition w a = Z w a := by
  funext n
  exact sum_layouts w a n ∅

/-- The partition sum on an open width-w strip with positive shared vacancy
weight cannot obey an eventual real constant-coefficient recurrence of
order smaller than floor(w/2)+1. -/
theorem width_bound (w : ℕ) (a : ℝ) (ha : 0 < a)
    (r N : ℕ) (c : ℕ → ℝ) (h : Recurs (partition w a) r N c) :
    w / 2 + 1 ≤ r := by
  rw [partition_eq] at h
  by_contra! hsmall
  obtain ⟨hp,he⟩ := first_arrival (w := w) (t := r) ha (by omega)
  have hz := lift_recurrence ha h (front w r)
  simp only [defect, zero_add] at hz
  rw [sum_eq_zero (fun i hi => by rw [he i (mem_range.mp hi), mul_zero]), sub_zero] at hz
  exact hp.ne' hz

/-- Even the coefficients and the starting length may vary with width. -/
theorem no_uniform_order (a : ℝ) (ha : 0 < a) :
    ¬ ∃ R : ℕ, ∀ w : ℕ, ∃ r N : ℕ, ∃ c : ℕ → ℝ, r ≤ R ∧ Recurs (partition w a) r N c := by
  rintro ⟨R,h⟩
  obtain ⟨r,N,c,hr,hh⟩ := h (2*R+2)
  have := width_bound _ a ha _ _ _ hh
  omega

end DimerStrip
