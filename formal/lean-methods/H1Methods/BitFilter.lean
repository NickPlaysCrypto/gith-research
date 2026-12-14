import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NoncommRing

/-!
An integral polynomial filter for a possibly noncommutative ring.
The two orders count how many more factors x or (1-x) are needed.
The (0,0) boundary is arbitrary and never reached from positive orders.
-/

namespace H1Methods.BitFilter

open Polynomial

variable {A : Type*} [Ring A]

/-- Pascal recurrence for the upper binomial tail. No division is required. -/
def gate (x : A) : ℕ → ℕ → A
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 => x * gate x m (n + 1) + (1 - x) * gate x (m + 1) n

theorem map_gate {B : Type*} [Ring B] (f : A →+* B) (x : A) (m n : ℕ) :
    f (gate x m n) = gate (f x) m n := by
  induction m generalizing n with
  | zero => simp [gate]
  | succ m ih =>
    induction n with
    | zero => simp [gate]
    | succ n jh =>
      rw [gate, gate.eq_3 (f x) m n, map_add, map_mul, map_mul, map_sub, map_one, ih, jh]

/-- A single integral polynomial works over all rings, including matrix rings. -/
theorem eval_gate (x : A) (m n : ℕ) :
    (gate (X : ℤ[X]) m n).eval₂ (Int.castRingHom A) x = gate x m n := by
  let f := eval₂RingHom' (Int.castRingHom A) x (fun a => Int.cast_commute a x)
  have h : f X = x := eval₂_X _ _
  exact (map_gate f X m n).trans (by rw [h])

theorem at_zero (x : A) (m n : ℕ) : x ^ m ∣ gate x m n := by
  induction m generalizing n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    induction n with
    | zero => rw [gate]; exact dvd_zero _
    | succ n jh =>
      rw [gate]
      refine dvd_add ?_ ?_
      · rw [pow_succ']
        exact mul_dvd_mul_left _ (ih _)
      · obtain ⟨z, hz⟩ := jh
        rw [hz, ← mul_assoc, ((Commute.one_left _).sub_left (Commute.self_pow x _)).eq,
          mul_assoc]
        exact dvd_mul_right _ _

theorem complement (x : A) (m n : ℕ) (h : 0 < m + n) :
    1 - gate x m n = gate (1 - x) n m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [gate, gate, sub_self]
  | succ m ih =>
    induction n with
    | zero => rw [gate, gate, sub_zero]
    | succ n jh =>
      rw [gate, gate.eq_3 (1 - x) n m, ← ih (n + 1) (by omega),
        ← jh (by omega)]
      noncomm_ring

theorem at_one (x : A) (m n : ℕ) (h : 0 < m + n) :
    (1 - x) ^ n ∣ 1 - gate x m n := by
  rw [complement x m n h]
  exact at_zero _ _ _

/-- Intertwiners survive application of the same filter. -/
theorem intertwine {x y a : A} (h : x * a = a * y) (m n : ℕ) :
    gate x m n * a = a * gate y m n := by
  induction m generalizing n with
  | zero => rw [gate, gate, one_mul, mul_one]
  | succ m ih =>
    induction n with
    | zero => rw [gate, gate, zero_mul, mul_zero]
    | succ n jh =>
      have hd : (1 - x) * a = a * (1 - y) := by
        rw [sub_mul, one_mul, h, mul_sub, mul_one]
      rw [gate, gate.eq_3 y m n, add_mul, mul_assoc, ih, ← mul_assoc, h,
        mul_assoc, mul_assoc (1 - x), jh, ← mul_assoc (1 - x), hd, mul_assoc a (1 - y),
        mul_add]

/-- Split the shifted filter on the two summands of an idempotent.
Only the perturbation needs to commute with e. -/
theorem split {e x : A} (he : e * e = e) (hx : Commute x e) (m n : ℕ) :
    gate (e + x) m n = gate x m n * (1 - e) + gate (1 + x) m n * e := by
  have h₀ : (e + x) * (1 - e) = (1 - e) * x := by
    rw [add_mul, mul_sub, mul_one, he, sub_self, zero_add, mul_sub, mul_one,
      sub_mul, one_mul, hx.eq]
  have h₁ : (e + x) * e = e * (1 + x) := by
    rw [add_mul, he, hx.eq, mul_add, mul_one]
  have c₀ := (Commute.one_right x).sub_right hx
  have c₁ := (Commute.one_left e).add_left hx
  rw [intertwine c₀.eq, intertwine c₁.eq, ← intertwine h₀, ← intertwine h₁,
    ← mul_add, sub_add_cancel, mul_one]

/-- The algebraic cancellation step in the bit identity. It holds to arbitrary
order and for commuting perturbations in any ring, including endomorphisms. -/
theorem shift_dvd {e x : A} (he : e * e = e) (hx : Commute x e) {k : ℕ} (hk : 0 < k) :
    x ^ k ∣ gate (e + x) k k - e := by
  have h₁ := at_one (1 + x) k k (by omega)
  rw [show 1 - (1 + x) = -x by abel] at h₁
  have hneg : x ^ k ∣ (-x) ^ k := by
    have h := ((Commute.one_right x).neg_right).mul_pow k
    rw [mul_neg, mul_one] at h
    rw [h]
    exact dvd_mul_right _ _
  rw [split he hx, add_sub_assoc, ← sub_one_mul]
  refine dvd_add (dvd_mul_of_dvd_left (at_zero _ _ _) _) (dvd_mul_of_dvd_left ?_ _)
  rw [← neg_sub, dvd_neg]
  exact hneg.trans h₁

theorem fixes {e : A} (he : e * e = e) {k : ℕ} (hk : 0 < k) :
    gate e k k = e := by
  have h := shift_dvd he (Commute.zero_left e) hk
  rw [add_zero, zero_pow hk.ne', zero_dvd_iff, sub_eq_zero] at h
  exact h

theorem degree (x : A[X]) (hx : x.natDegree ≤ 1) (m n : ℕ) :
    (gate x m n).natDegree ≤ m + n - 1 := by
  have hx' : (1 - x).natDegree ≤ 1 := (natDegree_sub_le 1 x).trans (max_le (by simp) hx)
  induction m generalizing n with
  | zero => simp [gate]
  | succ m ih =>
    induction n with
    | zero => simp [gate]
    | succ n jh =>
      rw [gate]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans ((Nat.add_le_add hx (ih (n + 1))).trans (by omega))
      · exact natDegree_mul_le.trans ((Nat.add_le_add hx' jh).trans (by omega))

/-- Apart from the constant e, every coefficient below order k is zero. -/
theorem low_coeff {e : A} (he : e * e = e) {k i : ℕ} (hi : i < k) :
    (gate (C e + X) k k).coeff i = if i = 0 then e else 0 := by
  have h := shift_dvd (e := C e) (x := X) (by rw [← map_mul, he]) X_mul (by omega : 0 < k)
  have hh := X_pow_dvd_iff.mp h i hi
  rwa [coeff_sub, sub_eq_zero, coeff_C] at hh

/-- No coefficient above the 2k-1 budget is needed. -/
theorem high_coeff (e : A) {k i : ℕ} (hk : 0 < k) (hi : k + k ≤ i) :
    (gate (C e + X) k k).coeff i = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have h := degree (C e + X) (by rw [natDegree_C_add]; exact natDegree_X_le) k k
  omega

/-- The left factors W may be arbitrary, in particular noncommuting. The
constant term yields e and all weights with indices 1 through k-1 disappear. -/
theorem cancel_weights {e : A} (he : e * e = e) {k : ℕ} (hk : 0 < k)
    (W : ℕ → A) (hW : W 0 = 1) :
    (∑ i ∈ Finset.range (k + k), W i * (gate (C e + X) k k).coeff i) =
      e + ∑ i ∈ Finset.range k, W (k + i) * (gate (C e + X) k k).coeff (k + i) := by
  rw [Finset.sum_range_add, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
  · rw [hW, one_mul, low_coeff he hk, if_pos rfl]
  · intro i hi hne
    rw [low_coeff he (Finset.mem_range.mp hi), if_neg hne, mul_zero]

/-- At order two the filter is the familiar cubic, over any ring. -/
theorem cubic (x : A) : gate x 2 2 = 3 * x ^ 2 - 2 * x ^ 3 := by
  simp only [gate]
  noncomm_ring

end H1Methods.BitFilter
