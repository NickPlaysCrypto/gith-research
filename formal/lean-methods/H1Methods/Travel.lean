import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bounds from displacements in a moving frame. Generalizes the
61-point proof of CayleyPy Conjecture 7 by @alireza-karimi to odd n coprime to 3.
Both costs apply to the same word, regardless of its final frame. -/

namespace H1Methods.Travel

open Equiv Finset

variable {n m : ℕ} [NeZero n]

/-- Least absolute distance of a residue from zero. -/
def dist (x : ZMod n) : ℕ := min x.val (n - x.val)

theorem representative (z : ℤ) : dist (z : ZMod n) ≤ z.natAbs := by
  have hn : 0 < n := NeZero.pos n
  unfold dist
  have hv := ZMod.val_intCast (n := n) z
  by_cases h : (n : ℤ) ≤ z.natAbs
  · have := ZMod.val_lt (z : ZMod n)
    omega
  by_cases hz : 0 ≤ z
  · rw [Int.emod_eq_of_lt hz (by omega)] at hv
    omega
  have he : z % (n : ℤ) = z + n := by
    calc
      _ = (z + n) % (n : ℤ) := by simp
      _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  omega

theorem dist_sum (hn : n = 2*m+1) : ∑ i : ZMod n, dist i = m*(m+1) := by
  let f (i : ℕ) := min i (n-i)
  have he : ∑ i : ZMod n, dist i = ∑ i ∈ range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
    unfold dist f
    have hi : ((ZMod.finEquiv n).toEquiv i).val = i.val := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ => rfl
    rw [hi]
  rw [he, show n = m+(m+1) by omega, sum_range_add, sum_range_succ', ← add_assoc,
    ← sum_add_distrib]
  have hh : ∑ i ∈ range m, (f i + f (m+(i+1))) = ∑ _i ∈ range m, m := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold f
    omega
  rw [hh, sum_const, card_range, smul_eq_mul, Nat.mul_add, Nat.mul_one]
  have hfm : f (m+0) = m := by unfold f; omega
  rw [hfm]

/-- The two reflected frames and the swap on a moving pair. -/
def frame (m : ℕ) (j : ZMod n) (e : Bool) : Perm (ZMod n) :=
  if e then Equiv.subLeft (j + m) else Equiv.addLeft j

def generators (n m : ℕ) : Set (Perm (ZMod n)) :=
  {Equiv.subLeft (m : ZMod n), Equiv.subLeft ((m : ZMod n)+1), swap 0 (m : ZMod n)}

def phase (r : ZMod n) (e : Bool) : ℤ :=
  let d := if e then min (2*r.val - 1) (2*n - 2*r.val)
           else min (2*r.val) (2*n - 1 - 2*r.val)
  ↑(n - 2 - d)

omit [NeZero n] in
theorem phase_bounds (r : ZMod n) (e : Bool) :
    0 ≤ phase r e ∧ phase r e ≤ ((n-2 : ℕ) : ℤ) := by
  simp only [phase]
  omega

theorem reflect_a (r : ZMod n) (e : Bool) :
    (phase r (!e) - phase r e).natAbs ≤ 1 := by
  have hr := ZMod.val_lt r
  cases e <;> simp only [phase, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_true, if_false] <;> omega

theorem advance (r : ZMod n) (hn : 1 < n) :
    (phase (r+1) true - phase r false).natAbs ≤ 1 := by
  have hr := ZMod.val_lt r
  have h1 : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  have hv := ZMod.val_add r 1
  rw [h1] at hv
  have hd : (r+1).val = r.val + 1 ∨ ((r+1).val = 0 ∧ r.val+1 = n) := by
    by_cases e : r.val+1 = n
    · rw [e, Nat.mod_self] at hv
      exact Or.inr ⟨hv, e⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      exact Or.inl hv
  simp only [phase, Bool.false_eq_true, if_true, if_false]
  omega

omit [NeZero n] in
theorem swap_phase (hn : n = 2*m+1) (hm : 0 < m) (j : ZMod n) (e : Bool) :
    phase (j-j) e = ((n-2 : ℕ) : ℤ) ∧ phase (j-(j+(m : ZMod n))) e = 0 := by
  have hz : (2 : ZMod n)*(m : ZMod n)+1 = 0 := by
    simpa only [hn, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using ZMod.natCast_self n
  have ha : j-(j+(m : ZMod n)) = ((m+1 : ℕ) : ZMod n) := by
    push_cast
    calc
      _ = (m+1 : ZMod n) - (2*(m : ZMod n)+1) := by ring
      _ = _ := by rw [hz, sub_zero]
  rw [ha, sub_self]
  cases e <;> simp only [phase, ZMod.val_natCast_of_lt (show m+1 < n by omega), ZMod.val_zero, Bool.false_eq_true, if_true, if_false] <;> omega

/-- In the current frame, a token contributes +1, -1 or 0 swap steps. -/
def step (m : ℕ) (j x : ZMod n) : ℤ :=
  if x = j then 1 else if x = j + (m : ZMod n) then -1 else 0

theorem step_total (hn : n = 2*m+1) (hm : 0 < m) (P : Perm (ZMod n)) (j : ZMod n) :
    ∑ i, (step m j (P i)).natAbs = 2 := by
  have hne : (m : ZMod n) ≠ 0 := by
    intro h
    have hh := ZMod.val_natCast_of_lt (show m < n by omega)
    rw [h, ZMod.val_zero] at hh
    omega
  have hj : j ≠ j + (m : ZMod n) := by simpa using hne
  have hit (x : ZMod n) : (step m j x).natAbs =
      (if x = j then 1 else 0) + (if x = j + (m : ZMod n) then 1 else 0) := by
    by_cases hx : x = j
    · simp [step, hx, hj]
    · by_cases ha : x = j + (m : ZMod n) <;> simp [step, hx, ha, hne]
  rw [Equiv.sum_comp P (fun x => (step m j x).natAbs)]
  simp_rw [hit]
  rw [sum_add_distrib]
  simp

omit [NeZero n] in
theorem change_position (m : ℕ) (j x : ZMod n) :
    swap j (j + (m : ZMod n)) x = x + (m : ZMod n) * (step m j x : ZMod n) := by
  rw [swap_apply_def]
  unfold step
  split_ifs with h h' <;> simp_all

omit [NeZero n] in
theorem change_phase (hn : n = 2*m+1) (hm : 0 < m) (j x : ZMod n) (e : Bool) :
    ((n-2 : ℕ) : ℤ) * step m j x +
      phase (j - swap j (j + (m : ZMod n)) x) e = phase (j-x) e := by
  obtain ⟨hu,hv⟩ := swap_phase hn hm j e
  rw [swap_apply_def]
  unfold step
  split_ifs with h h'
  · rw [h, hv, hu, mul_one, add_zero]
  · rw [h', hv, hu, mul_neg_one, neg_add_cancel]
  · rw [mul_zero, zero_add]

omit [NeZero n] in
theorem swap_frame (m : ℕ) (j : ZMod n) (e : Bool) :
    swap j (j + (m : ZMod n)) * frame m j e * swap 0 (m : ZMod n) = frame m j e := by
  rw [mul_assoc, mul_swap_eq_swap_mul]
  have he : swap (frame m j e 0) (frame m j e (m : ZMod n)) =
      swap j (j + (m : ZMod n)) := by
    cases e
    · change swap (j+0) (j + (m : ZMod n)) = _
      rw [add_zero]
    · simp [frame, swap_comm]
  rw [he]
  ext x
  simp

/-- A word splits into S swaps and H frame moves. The two displacement budgets
hold simultaneously for the final token permutation P, cursor j and orientation e. -/
def accounts (m : ℕ) (W : Perm (ZMod n)) (len : ℕ) : Prop :=
  ∃ (P : Perm (ZMod n)) (j : ZMod n) (e : Bool) (z : ZMod n → ℤ) (S H : ℕ),
    P * W = frame m j e ∧
    (∀ i, P i = i + (m : ZMod n) * (z i : ZMod n)) ∧
    (∑ i, (z i).natAbs) ≤ 2*S ∧
    (∀ i, (((n-2 : ℕ) : ℤ) * z i + phase (j-P i) e - phase (0-i) false).natAbs ≤ H) ∧
    S + H = len

theorem pay_reflection {W g : Perm (ZMod n)} {len : ℕ}
    (h : accounts m W len)
    (move : ∀ (j : ZMod n) (e : Bool), ∃ k : ZMod n,
      frame m j e * g = frame m k (!e) ∧
      ∀ x, (phase (k-x) (!e) - phase (j-x) e).natAbs ≤ 1) :
    accounts m (W*g) (len+1) := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hs,ht,hl⟩ := h
  obtain ⟨k,hk,hd⟩ := move j e
  refine ⟨P,k,!e,z,S,H+1,?_,hp,hs,?_,by omega⟩
  · rw [← mul_assoc,hf,hk]
  · intro i
    have := ht i
    have := hd (P i)
    omega

theorem pay_swap (hn : n = 2*m+1) (hm : 0 < m) {W : Perm (ZMod n)} {len : ℕ}
    (h : accounts m W len) :
    accounts m (W * swap 0 (m : ZMod n)) (len+1) := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hs,ht,hl⟩ := h
  let t := swap j (j + (m : ZMod n))
  refine ⟨t * P,j,e,(fun i => z i + step m j (P i)),S+1,H,?_,?_,?_,?_,by omega⟩
  · rw [← mul_assoc, mul_assoc t P W, hf]
    exact swap_frame _ _ _
  · intro i
    rw [Perm.mul_apply, change_position, Int.cast_add, mul_add, ← add_assoc, ← hp]
  · calc
      _ ≤ ∑ i, ((z i).natAbs + (step m j (P i)).natAbs) :=
        sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ ≤ _ := by rw [sum_add_distrib, step_total hn hm]; omega
  · intro i
    rw [Perm.mul_apply, mul_add, add_assoc, change_phase hn hm]
    exact ht i

theorem track (hn : n = 2*m+1) (hm : 0 < m) (w : List (Perm (ZMod n)))
    (hw : ∀ s ∈ w, s ∈ generators n m) : accounts m w.prod w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1,0,false,(fun _ => 0),0,0,?_,?_,?_,?_,rfl⟩
    · ext x
      change x = 0 + x
      rw [zero_add]
    · simp
    · simp
    · simp
  | append_singleton w s ih =>
    have h := ih (fun g h => hw g (by simp [h]))
    have hs := hw s (by simp)
    simp only [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    rcases hs with rfl|rfl|hmem
    · apply pay_reflection h
      intro j e
      refine ⟨j, ?_, fun x => reflect_a _ _⟩
      ext x
      cases e <;> simp [frame, Perm.mul_apply, Equiv.addLeft] <;> ring
    · apply pay_reflection h
      intro j e
      cases e
      · refine ⟨j+1, ?_, ?_⟩
        · ext x
          simp [frame, Perm.mul_apply, Equiv.addLeft]
          ring
        · intro x
          rw [show j+1-x = j-x+1 by ring]
          exact advance _ (by omega)
      · refine ⟨j-1, ?_, ?_⟩
        · ext x
          simp [frame, Perm.mul_apply, Equiv.addLeft]
          ring
        · intro x
          have hh := advance (j-1-x) (by omega)
          rw [show j-1-x+1 = j-x by ring] at hh
          change (phase (j-1-x) false - phase (j-x) true).natAbs ≤ 1
          omega
    · have he : s = swap 0 (m : ZMod n) := hmem
      rw [he]
      exact pay_swap hn hm h

omit [NeZero n] in
/-- The signed step counts of any word for doubling cover every residue,
even when the last reflection has reversed the cursor. -/
theorem terminal (hn : n = 2*m+1) (h3 : Nat.Coprime 3 n)
    (P W : Perm (ZMod n)) (j : ZMod n) (e : Bool) (z : ZMod n → ℤ)
    (hf : P * W = frame m j e) (hp : ∀ i, P i = i + (m : ZMod n) * (z i : ZMod n))
    (hd : ∀ x, W x = 2*x) :
    Function.Injective (fun i => (z i : ZMod n)) := by
  have hz : 2 * (m : ZMod n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [hn, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      using ZMod.natCast_self n
  have formula (i : ZMod n) : (z i : ZMod n) =
      if e then 3*i+1-2*j else i-2*j := by
    let x := ((m : ZMod n)+1)*i
    have hx : W x = i := by
      rw [hd]
      dsimp [x]
      rw [← mul_assoc, mul_add, hz]
      ring
    have hpos : P i = frame m j e x := by
      rw [← hx, ← Perm.mul_apply, hf]
    calc
      _ = -(2 * (m : ZMod n)) * (z i : ZMod n) := by rw [hz]; ring
      _ = 2*i - 2*P i := by rw [hp]; ring
      _ = _ := by
        rw [hpos]
        cases e
        · change 2*i - 2*(j+(((m : ZMod n)+1)*i)) = i-2*j
          calc
            _ = -(2 * (m : ZMod n))*i - 2*j := by ring
            _ = _ := by rw [hz]; ring
        · change 2*i - 2*(j+(m : ZMod n)-(((m : ZMod n)+1)*i)) = 3*i+1-2*j
          calc
            _ = (4+2*(m : ZMod n))*i - 2*(m : ZMod n) - 2*j := by ring
            _ = _ := by rw [hz]; ring
  intro a b h
  change (z a : ZMod n) = (z b : ZMod n) at h
  have hu : IsUnit (3 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 3 n).mpr h3
  rw [formula, formula] at h
  cases e
  · simpa using h
  · exact hu.mul_right_inj.mp (by simpa only [if_true, sub_left_inj, add_left_inj] using h)

/-- A reusable endpoint criterion. Any complete residue list forces both costs. -/
theorem budgets (hn : n = 2*m+1) (z : ZMod n → ℤ)
    (hz : Function.Injective (fun i => (z i : ZMod n)))
    (S H : ℕ) (hs : ∑ i, (z i).natAbs ≤ 2*S)
    (ht : ∀ i, (n-2) * (z i).natAbs ≤ H + (n-2)) :
    m*(m+1) ≤ 2*S ∧ (n-2)*(m-1) ≤ H := by
  let p : Perm (ZMod n) := Equiv.ofBijective _ ⟨hz, Finite.injective_iff_surjective.mp hz⟩
  constructor
  · rw [← dist_sum hn, ← Equiv.sum_comp p dist]
    exact le_trans (sum_le_sum fun i _ => representative (z i)) hs
  · obtain ⟨i,hi⟩ := p.surjective (m : ZMod n)
    have hdist : m ≤ (z i).natAbs := by
      have hd : dist (p i) ≤ (z i).natAbs := representative (z i)
      rw [hi, dist, ZMod.val_natCast_of_lt (show m < n by omega)] at hd
      omega
    have h := (Nat.mul_le_mul_left (n-2) hdist).trans (ht i)
    rw [Nat.mul_sub, Nat.mul_one]
    omega

/-- Lower bound for *all* words, with no search and no primality hypothesis. -/
theorem doubling_bound (hn : n = 2*m+1) (hm : 0 < m) (h3 : Nat.Coprime 3 n)
    (w : List (Perm (ZMod n))) (hw : ∀ s ∈ w, s ∈ generators n m)
    (hd : ∀ x, w.prod x = 2*x) :
    m*(m+1)/2 + (n-2)*(m-1) ≤ w.length := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hs,ht,hl⟩ := track hn hm w hw
  have hz := terminal hn h3 P w.prod j e z hf hp hd
  have hcost (i : ZMod n) : (n-2)*(z i).natAbs ≤ H + (n-2) := by
    have h := ht i
    have h₁ := phase_bounds (j-P i) e
    have h₂ := phase_bounds (0-i) false
    have hu : (((n-2 : ℕ) : ℤ) * z i).natAbs ≤ H + (n-2) := by omega
    simpa [Int.natAbs_mul] using hu
  obtain ⟨hS,hH⟩ := budgets hn z hz S H hs hcost
  omega

theorem violates (hn : n = 2*m+1) (h53 : 53 ≤ n) (h3 : Nat.Coprime 3 n)
    (w : List (Perm (ZMod n))) (hw : ∀ s ∈ w, s ∈ generators n m)
    (hd : ∀ x, w.prod x = 2*x) :
    n*n/2 + 4*n < w.length := by
  have h := doubling_bound hn (by omega) h3 w hw hd
  have h' : n*n + 8*n + 2 ≤ m*(m+1) + 2*((n-2)*(m-1)) := by
    have hv : 26 ≤ (m : ℤ) := by omega
    zify [show 2 ≤ n by omega, show 1 ≤ m by omega]
    have hh : (n : ℤ) = 2*m+1 := by omega
    rw [hh]
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-26 by omega) (show 0 ≤ (m : ℤ)-25 by omega)]
  omega

omit [NeZero n] in
theorem involution {s : Perm (ZMod n)} (h : s ∈ generators n m) : s⁻¹ = s := by
  apply inv_eq_of_mul_eq_one_left
  ext x
  rcases h with rfl | rfl | h
  · simp
  · simp
  · have es : s = swap 0 (m : ZMod n) := h
    simp [es]

/-- The product of the reflections is a full cycle. Its m-th power connects
the two points in the swap, and m is coprime to the cycle length. -/
theorem generates (hn : n = 2*m+1) (hm : 0 < m) :
    Subgroup.closure (generators n m) = ⊤ := by
  let r : Perm (ZMod n) := Equiv.addLeft 1
  have hne : (1 : ZMod n) ≠ 0 := by
    intro h
    have he := ZMod.val_one_eq_one_mod n
    rw [h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hmove (x : ZMod n) : r x ≠ x := by
    change 1+x ≠ x
    simpa using hne
  have hp (k : ℕ) : (r ^ k) 0 = (k : ZMod n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Nat.cast_succ]
      exact add_comm _ _
  have hc : r.IsCycle := by
    refine ⟨0,hmove 0, fun y _ => ⟨(y.val : ℤ), ?_⟩⟩
    rw [zpow_natCast, hp, ZMod.natCast_zmod_val]
  have hs : r.support = univ := by
    ext x
    simp [Perm.mem_support, hmove]
  have hcop : Nat.Coprime m (Fintype.card (ZMod n)) := by
    rw [ZMod.card, hn, Nat.mul_comm, Nat.coprime_mul_left_add_right]
    simp
  have hg := Perm.closure_cycle_coprime_swap hcop hc hs 0
  rw [hp] at hg
  apply top_unique
  rw [← hg, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · have he : r = (Equiv.subLeft ((m : ZMod n)+1) : Perm (ZMod n)) *
        Equiv.subLeft (m : ZMod n) := by
      ext x
      change 1+x = (m : ZMod n)+1-((m : ZMod n)-x)
      ring
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [generators]))
      (Subgroup.subset_closure (by simp [generators]))
  · exact Subgroup.subset_closure (by simp [generators])

/-- Every group element has a positive word in the same three generators. -/
theorem reachable (hn : n = 2*m+1) (hm : 0 < m) (g : Perm (ZMod n)) :
    ∃ w : List (Perm (ZMod n)), (∀ s ∈ w, s ∈ generators n m) ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure (generators n m) := by rw [generates hn hm]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ ih ik =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := ik
    refine ⟨v++w, ?_, List.prod_append⟩
    intro s hs
    exact (List.mem_append.mp hs).elim (hv s) (hw s)
  | inv x _ ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    refine ⟨(w.map (fun s => s⁻¹)).reverse, ?_, w.prod_inv_reverse.symm⟩
    intro s hs
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    rw [involution (hw g hg)]
    exact hw g hg

/-- A concrete attainable endpoint, together with its uniform lower bound. -/
theorem obstruction (hn : n = 2*m+1) (h53 : 53 ≤ n) (h3 : Nat.Coprime 3 n) :
    ∃ D : Perm (ZMod n), (∀ x, D x = 2*x) ∧
      (∃ w : List (Perm (ZMod n)), (∀ s ∈ w, s ∈ generators n m) ∧ w.prod = D) ∧
      ∀ w : List (Perm (ZMod n)), (∀ s ∈ w, s ∈ generators n m) → w.prod = D →
        n*n/2 + 4*n < w.length := by
  have hu : IsUnit (2 : ZMod n) := by
    have hc : Nat.Coprime 2 n := by
      rw [hn, Nat.coprime_mul_left_add_right]
      simp
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hc
  have hi : Function.Injective (fun x : ZMod n => 2*x) := fun _ _ e => hu.mul_right_inj.mp e
  let D : Perm (ZMod n) := Equiv.ofBijective _ ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨D,fun _ => rfl, reachable hn (by omega) D, ?_⟩
  intro w hw he
  exact violates hn h53 h3 w hw (fun x => by rw [he]; rfl)

end H1Methods.Travel
