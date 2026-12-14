import H1Methods.Travel
import Mathlib.Tactic.LinearCombination

/-! Two simultaneous costs for words in a three-involution generating set.
The original moving frame and phase are due to @alireza-karimi (PR 70278). -/
namespace Circular
open Equiv Finset H1Methods.Travel
variable {n m c : ℕ} [NeZero n]

def gap (k x y : ZMod n) : ℤ := ((k*(y-x)).val : ℤ)

def cost (k : ZMod n) (P : Perm (ZMod n)) : ℕ :=
  ∑ d : ZMod n, (∑ i : ZMod n, (gap k (P i) (P (i+d)) - gap k i (i+d))).natAbs

def fee (j r x y : ZMod n) : ℕ :=
  (if x=j ∧ y=j+r then n else 0) + (if y=j ∧ x=j+r then n else 0)

theorem local_step (k : ZMod n) (hk : k*m=1) (hne : (m : ZMod n) ≠ 0)
    (j x y : ZMod n) :
    let T := swap j (j+(m : ZMod n))
    (gap k (T x) (T y) - gap k x y - (step m j y - step m j x)).natAbs ≤ fee j m x y := by
  intro T
  by_cases hxy : x=y
  · subst y; simp [gap]
  have hinj : Function.Injective (fun a : ZMod n => k*a) := by
    intro a b h
    simpa only [← mul_assoc, mul_comm (m:ZMod n) k, hk, one_mul] using
      congrArg (fun z : ZMod n => m*z) h
  have bounds (a b : ZMod n) (h : a ≠ b) : 0 < gap k a b ∧ gap k a b < n := by
    have h0 : k*(b-a) ≠ 0 := by
      intro hb
      have := hinj (a₁ := b-a) (a₂ := 0) (by simpa using hb)
      exact h (sub_eq_zero.mp this).symm
    have h1 := (ZMod.val_eq_zero _).not.mpr h0
    have h2 := ZMod.val_lt (k*(b-a))
    unfold gap
    omega
  have h1 := bounds x y hxy
  have h2 := bounds (T x) (T y) (T.injective.ne hxy)
  let z := gap k x y + (step m j y - step m j x)
  have hz : gap k (T x) (T y) = z % n := by
    rw [← ZMod.val_intCast (n := n)]
    unfold gap
    congr 3
    simp only [z, gap, T, change_position, Int.cast_add, Int.cast_sub,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination (↑(step m j y) - ↑(step m j x)) * hk
  have hj : j ≠ j + (m : ZMod n) := by simpa using hne
  have limits : -1 ≤ z ∧ z ≤ n+1 ∧ (fee j m x y < n → 0 ≤ z ∧ z ≤ n) := by
    simp only [z,fee,step]
    split_ifs <;> simp_all only [and_true, and_false, not_true_eq_false,
      not_false_eq_true] <;> omega
  have ha : z % (n:ℤ) = z ∨ z % (n:ℤ) = z-n ∨ z % (n:ℤ) = z+n := by
    by_cases h : z < 0
    · right; right
      simpa using (Int.emod_eq_of_lt (a := z+n) (b := (n:ℤ)) (by omega) (by omega))
    by_cases h' : z < (n:ℤ)
    · exact Or.inl (Int.emod_eq_of_lt (by omega) h')
    right; left
    simpa using (Int.emod_eq_of_lt (a := z-n) (b := (n:ℤ)) (by omega) (by omega))
  unfold z at *
  omega

theorem pay (k : ZMod n) (hk : k*m=1) (hne : (m : ZMod n) ≠ 0)
    (j : ZMod n) (P : Perm (ZMod n)) :
    cost k (swap j (j+(m:ZMod n))*P) ≤ cost k P + n*2 := by
  let T := swap j (j+(m:ZMod n))
  have hf : ∑ d : ZMod n, ∑ i : ZMod n, fee j m (P i) (P (i+d)) = n*2 := by
    rw [sum_comm]
    have hs (i : ZMod n) : ∑ d : ZMod n, fee j m (P i) (P (i+d)) =
        ∑ y, fee j m (P i) y := Equiv.sum_comp ((Equiv.addLeft i).trans P) _
    simp_rw [hs]
    rw [Equiv.sum_comp P (fun x => ∑ y, fee j m x y)]
    simp [fee, sum_add_distrib, ite_and, mul_two]
  unfold cost
  rw [← hf, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  let f (i : ZMod n) := gap k (P i) (P (i+d)) - gap k i (i+d)
  let g (i : ZMod n) := gap k (T (P i)) (T (P (i+d))) - gap k i (i+d)
  let a (i : ZMod n) := step m j (P i)
  let b (i : ZMod n) := g i - f i - (a (i+d)-a i)
  have hb : (∑ i, b i).natAbs ≤ ∑ i, fee j m (P i) (P (i+d)) := by
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    unfold b g f a
    rw [sub_sub_sub_cancel_right]
    exact local_step k hk hne j _ _
  have ha : ∑ i, a (i+d) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight d) a
  have he : ∑ i, g i = (∑ i, f i) + ∑ i, b i := by
    simp only [b,sum_sub_distrib,ha]
    ring
  change (∑ i, g i).natAbs ≤ (∑ i, f i).natAbs + _
  rw [he]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left hb _)

def phi (c : ℕ) (r : ZMod n) (e : Bool) : ℤ :=
  max 0 (phase r e - ((↑(n-2 : ℕ) : ℤ) - c))

omit [NeZero n] in
theorem lipschitz {r r' : ZMod n} {e e' : Bool}
    (h : (phase r' e' - phase r e).natAbs ≤ 1) :
    (phi c r' e' - phi c r e).natAbs ≤ 1 := by
  unfold phi
  omega

theorem at_swap (hm : 0 < m) (hm' : 2*m < n) (hc : c=2*m-1)
    (j x : ZMod n) (e : Bool) :
    (c : ℤ)*step m j x + phi c (j-swap j (j+(m:ZMod n)) x) e = phi c (j-x) e := by
  have hv : (j-(j+(m:ZMod n))).val = n-m := by
    have h : (m:ZMod n) ≠ 0 := by
      rw [Ne, ← ZMod.val_eq_zero,ZMod.val_natCast_of_lt (by omega)]
      omega
    have : NeZero (m:ZMod n) := ⟨h⟩
    rw [show j-(j+(m:ZMod n)) = -(m:ZMod n) by ring, ZMod.val_neg_of_ne_zero,
      ZMod.val_natCast_of_lt (by omega)]
  have hz : phi c (j-j) e = c ∧ phi c (j-(j+(m:ZMod n))) e = 0 := by
    cases e <;> simp only [phi,phase,sub_self,hv,ZMod.val_zero,Bool.false_eq_true,if_true,if_false] <;> omega
  rw [swap_apply_def]
  unfold step
  split_ifs with h h'
  · rw [h,hz.1,hz.2,mul_one,add_zero]
  · rw [h',hz.1,hz.2,mul_neg_one,neg_add_cancel]
  · rw [mul_zero,zero_add]

def book (k : ZMod n) (m c : ℕ) (W : Perm (ZMod n)) (len : ℕ) : Prop :=
  ∃ (P : Perm (ZMod n)) (j : ZMod n) (e : Bool) (z : ZMod n → ℤ) (S H : ℕ),
    P * W = frame m j e ∧
    (∀ i, P i = i + (m : ZMod n) * (z i : ZMod n)) ∧
    cost k P ≤ n*2*S ∧
    (∀ i, ((c : ℤ) * z i + phi c (j-P i) e - phi c (0-i) false).natAbs ≤ H) ∧
    S + H = len

theorem charge_frame {k : ZMod n} {W g : Perm (ZMod n)} {len : ℕ}
    (h : book k m c W len)
    (move : ∀ (j : ZMod n) (e : Bool), ∃ k : ZMod n,
      frame m j e * g = frame m k (!e) ∧
      ∀ x, (phi c (k-x) (!e) - phi c (j-x) e).natAbs ≤ 1) :
    book k m c (W*g) (len+1) := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hs,ht,hl⟩ := h
  obtain ⟨k,hk,hd⟩ := move j e
  refine ⟨P,k,!e,z,S,H+1,?_,hp,hs,?_,by omega⟩
  · rw [← mul_assoc,hf,hk]
  · intro i
    have := ht i
    have := hd (P i)
    omega

theorem charge_swap {k : ZMod n} (hk : k*m=1) (hm : 0 < m) (hn : 2*m<n) (hc : c=2*m-1) {W : Perm (ZMod n)} {len : ℕ}
    (h : book k m c W len) :
    book k m c (W * swap 0 (m : ZMod n)) (len+1) := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hs,ht,hl⟩ := h
  let t := swap j (j + (m : ZMod n))
  refine ⟨t * P,j,e,(fun i => z i + step m j (P i)),S+1,H,?_,?_,?_,?_,by omega⟩
  · rw [← mul_assoc, mul_assoc t P W, hf]
    exact swap_frame _ _ _
  · intro i
    rw [Perm.mul_apply, change_position, Int.cast_add, mul_add, ← add_assoc, ← hp]
  · have hne : (m:ZMod n) ≠ 0 := by
      rw [Ne, ← ZMod.val_eq_zero,ZMod.val_natCast_of_lt (by omega)]
      omega
    rw [Nat.mul_succ]
    exact (pay k hk hne j P).trans (Nat.add_le_add_right hs _)
  · intro i
    rw [Perm.mul_apply, mul_add, add_assoc, at_swap hm hn hc]
    exact ht i

theorem follow {k : ZMod n} (hk : k*m=1) (hm : 0 < m) (hn : 2*m<n) (hc : c=2*m-1) (w : List (Perm (ZMod n)))
    (hw : ∀ s ∈ w, s ∈ generators n m) : book k m c w.prod w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1,0,false,(fun _ => 0),0,0,?_,?_,?_,?_,rfl⟩
    · ext x
      change x = 0 + x
      rw [zero_add]
    · simp
    · simp [cost]
    · simp
  | append_singleton w s ih =>
    have h := ih (fun g h => hw g (by simp [h]))
    have hs := hw s (by simp)
    simp only [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    rcases hs with rfl|rfl|hmem
    · apply charge_frame h
      intro j e
      refine ⟨j, ?_, fun x => lipschitz (reflect_a _ _)⟩
      ext x
      cases e <;> simp [frame, Perm.mul_apply, Equiv.addLeft] <;> ring
    · apply charge_frame h
      intro j e
      cases e
      · refine ⟨j+1, ?_, ?_⟩
        · ext x
          simp [frame, Perm.mul_apply, Equiv.addLeft]
          ring
        · intro x
          rw [show j+1-x = j-x+1 by ring]
          exact lipschitz (advance _ (by omega))
      · refine ⟨j-1, ?_, ?_⟩
        · ext x
          simp [frame, Perm.mul_apply, Equiv.addLeft]
          ring
        · intro x
          have hh := lipschitz (c := c) (advance (j-1-x) (by omega))
          rw [show j-1-x+1 = j-x by ring] at hh
          change (phi c (j-1-x) false - phi c (j-x) true).natAbs ≤ 1
          omega
    · have he : s = swap 0 (m : ZMod n) := hmem
      rw [he]
      exact charge_swap hk hm hn hc h

def score (a : ZMod n) : ℕ := ∑ i : ZMod n, ((↑(a*i).val : ℤ) - i.val).natAbs

theorem score_eq (k a b : ZMod n) (hk : k*m=1) (P : Perm (ZMod n))
    (hp : ∀ i, P i = a*i+b) : cost k P = n * score a := by
  let u : Units (ZMod n) := ⟨k,m,hk,(mul_comm _ _).trans hk⟩
  let f (i : ZMod n) := ((↑(a*i).val : ℤ) - i.val).natAbs
  have he : score a = ∑ d, f (k*d) := (Equiv.sum_comp (Units.mulLeft u) f).symm
  rw [cost, he, Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hh (i : ZMod n) : gap k (P i) (P (i+d)) - gap k i (i+d) =
      (↑(a*(k*d)).val : ℤ) - (k*d).val := by
    rw [gap,gap,hp,hp,show k*(a*(i+d)+b-(a*i+b))=a*(k*d) by ring,show i+d-i=d by ring]
  simp only [hh,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Int.natAbs_mul, Int.natAbs_natCast,f]

theorem bound {k t : ZMod n} {R B : ℕ}
    (hk : k*m=1) (hm : 0 < m) (hn : 2*m<n) (hc : c=2*m-1)
    (hs : ∀ u : ZMod n, u=t ∨ u= -t → B ≤ score u)
    (far : ∀ u : ZMod n, u=t ∨ u= -t → ∀ b : ZMod n, ∃ i, R ≤ dist ((u-1)*i+b))
    (w : List (Perm (ZMod n))) (hw : ∀ s ∈ w, s ∈ generators n m)
    (target : ∀ i, w.prod (t*i) = i) :
    B + 2*(c*(R-1)) ≤ 2*w.length := by
  obtain ⟨P,j,e,z,S,H,hf,hp,hpay,ht,hl⟩ := follow hk hm hn hc w hw
  have he : ∃ u b : ZMod n, (u=t ∨ u= -t) ∧ ∀ i, P i=u*i+b := by
    have aux (i : ZMod n) : P i = frame m j e (t*i) := by
      rw [← hf, Perm.mul_apply, target]
    cases e
    · exact ⟨t,j,Or.inl rfl,fun i => (aux i).trans (add_comm _ _)⟩
    · refine ⟨-t,j+m,Or.inr rfl,fun i => (aux i).trans ?_⟩
      change j+m-t*i=_
      ring
  obtain ⟨u,b,hu,hb⟩ := he
  rw [score_eq k u b hk P hb,Nat.mul_assoc] at hpay
  have s := (hs u hu).trans (Nat.le_of_mul_le_mul_left hpay (NeZero.pos n))
  obtain ⟨i,hi⟩ := far u hu (k*b)
  have hz : (z (m*i) : ZMod n) = (u-1)*i+k*b := by
    have hv := congrArg (fun v : ZMod n => k*v) ((hp (m*i)).symm.trans (hb (m*i)))
    simp only [mul_add,← mul_assoc,hk,one_mul] at hv
    rw [mul_comm k u,mul_assoc u k _,hk,mul_one] at hv
    linear_combination hv
  rw [← hz] at hi
  have hr := hi.trans (representative _)
  have ht' := ht (m*i)
  have hph (x : ZMod n) (v : Bool) : 0 ≤ phi c x v ∧ phi c x v ≤ c := by
    have := phase_bounds x v
    unfold phi
    omega
  have := hph (j-P (m*i)) e
  have := hph (0-m*i) false
  have cond : c * (z (m*i)).natAbs ≤ H+c := by
    rw [← Int.natAbs_natCast c,← Int.natAbs_mul]
    omega
  have high := (Nat.mul_le_mul_left c hr).trans cond
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem approach (b : ZMod n) (d : ℕ) (hd : 0<d) :
    ∃ i : ZMod n, n/2-(d-1) ≤ dist ((d:ZMod n)*i+b) := by
  let z : ZMod n := ((n/2:ℕ) : ZMod n)-b
  let r := z.val % d
  have h := Nat.mod_lt z.val hd
  refine ⟨↑(z.val / d),?_⟩
  by_cases hr : n/2 < r
  · unfold r at hr
    omega
  have e : (d:ZMod n)*↑(z.val / d)+b = ((n/2-r:ℕ) : ZMod n) := by
    have he : (r:ZMod n)+d*↑(z.val/d)=z := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [Nat.cast_sub (by omega)]
    unfold z at he
    linear_combination he
  have := NeZero.pos n
  rw [e,dist,ZMod.val_natCast_of_lt (by omega)]
  unfold r at *
  omega

theorem all_orders {k : ZMod n} {t : ℕ}
    (hk : k*m=1) (hm : 0 < m) (hn : 2*m<n) (ht : 1<t)
    (w : List (Perm (ZMod n))) (hw : ∀ s ∈ w, s ∈ generators n m)
    (target : ∀ i, w.prod (t*i) = i) :
    min (score (t:ZMod n)) (score (-(t:ZMod n))) +
      2*((2*m-1)*(n/2-t-1)) ≤ 2*w.length := by
  apply bound hk hm hn rfl _ _ w hw target
  · rintro u (rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rintro u (rfl | rfl) b
    · obtain ⟨i,h⟩ := approach b (t-1) (by omega)
      rw [Nat.cast_sub (by omega),Nat.cast_one] at h
      exact ⟨i,le_trans (by omega) h⟩
    · obtain ⟨i,h⟩ := approach b (t+1) (by omega)
      refine ⟨-i,?_⟩
      rw [show (-(t:ZMod n)-1)*(-i)=((t+1:ℕ):ZMod n)*i by push_cast; ring]
      exact h

def energy (x : ZMod n) : ℤ := (x.val:ℤ)*(n-(x.val:ℤ))

theorem sum_energy :
    6*(∑ i : ZMod n, energy i) = (n:ℤ)^3-n := by
  let f (i : ℕ) := (i:ℤ)*(n-(i:ℤ))
  have he : (∑ i : ZMod n, energy i) = ∑ i ∈ range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
    have hi : ((ZMod.finEquiv n).toEquiv i).val = i.val := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ => rfl
    simp only [energy, f, hi]
  have h (r : ℕ) : 6*(∑ i ∈ range r, f i) =
      (r:ℤ)*(r-1)*(3*n-2*r+1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih]
      unfold f
      push_cast
      ring
  rw [he,h]
  ring

theorem neg_energy (x : ZMod n) : energy (-x) = energy x := by
  by_cases h : x=0
  · simp [h]
  have : NeZero x := ⟨h⟩
  rw [energy,energy,ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt _).le]
  ring

theorem abs_energy (x y : ZMod n) :
    (n:ℤ) * ↑((x.val:ℤ)-y.val).natAbs =
      ((x.val:ℤ)-y.val)^2 + energy (x-y) := by
  have aux (a b : ZMod n) (h : b.val ≤ a.val) :
      (n:ℤ) * ↑((a.val:ℤ)-b.val).natAbs =
      ((a.val:ℤ)-b.val)^2 + energy (a-b) := by
    have ha : (↑((a.val:ℤ)-b.val).natAbs:ℤ)=(a.val:ℤ)-b.val := by omega
    rw [ha,energy,ZMod.val_sub h,Nat.cast_sub h]
    ring
  rcases le_total y.val x.val with h|h
  · exact aux x y h
  have ht := aux y x h
  rw [← neg_energy (y-x),neg_sub] at ht
  rw [show ((x.val:ℤ)-y.val).natAbs=((y.val:ℤ)-x.val).natAbs by omega,ht]
  ring

theorem two_signs (x i : ZMod n) (ha : x=0 ↔ i=0) :
    (n:ℤ) * (↑(((x).val:ℤ)-i.val).natAbs + ↑(((-x).val:ℤ)-i.val).natAbs) =
    ((n:ℤ)^2 - (if i=0 then (n:ℤ)^2 else 0)) - 2*energy i - 2*energy (x) +
      energy (x-i) + energy (x+i) := by
  by_cases hi : i=0
  · simp [hi,ha.mpr hi,energy]
  have ht := abs_energy (x) i
  rw [if_neg hi,mul_add,ht,abs_energy,show -(x)-i = -(x+i) by ring,
    neg_energy]
  have hy : x ≠ 0 := ha.not.mpr hi
  have : NeZero (x) := ⟨hy⟩
  rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt _).le]
  unfold energy
  ring


theorem pair_energy (a i : ZMod n) (ha : IsUnit a) :
    (n:ℤ) * (↑(((a*i).val:ℤ)-i.val).natAbs + ↑((((-a)*i).val:ℤ)-i.val).natAbs) =
    ((n:ℤ)^2 - (if i=0 then (n:ℤ)^2 else 0)) - 2*energy i - 2*energy (a*i) +
      energy ((a-1)*i) + energy ((a+1)*i) := by
  have h : a*i=0 ↔ i=0 := by simpa only [mul_zero] using (show a*i=a*0 ↔ i=0 from ha.mul_right_inj)
  rw [neg_mul,sub_mul,add_mul,one_mul]
  exact two_signs _ _ h

theorem sum_unit (a : ZMod n) (ha : IsUnit a) :
    ∑ i, energy (a*i) = ∑ i : ZMod n, energy i := by
  obtain ⟨u,rfl⟩ := ha
  exact Equiv.sum_comp (Units.mulLeft u) energy

theorem root_score (a : ZMod n) (hr : a*a= -1) (h2 : IsUnit (2:ZMod n)) :
    6*score a = (n-1)*(2*n-1) := by
  have ha : IsUnit a := IsUnit.of_mul_eq_one (-a) (by rw [mul_neg,hr,neg_neg])
  have hu : IsUnit ((a-1)*(a+1)) := by
    rw [show (a-1)*(a+1)=a*a-1 by ring,hr,show (-1:ZMod n)-1= -2 by ring]
    exact h2.neg
  have hs : score (-a) = score a := by
    let u : Units (ZMod n) := ⟨a,-a,by rw [mul_neg,hr,neg_neg],by rw [neg_mul,hr,neg_neg]⟩
    unfold score
    rw [← Equiv.sum_comp (Units.mulLeft u) (fun i => ((↑(-a*i).val:ℤ)-i.val).natAbs)]
    refine sum_congr rfl fun i _ => ?_
    change ((↑(-a*(a*i)).val:ℤ)-(a*i).val).natAbs = _
    rw [← mul_assoc,neg_mul,hr,neg_neg,one_mul]
    omega
  have ht := sum_congr (s₁ := (univ:Finset (ZMod n))) rfl (fun i _ => pair_energy a i ha)
  rw [← Finset.mul_sum,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at ht
  change (n:ℤ)*(↑(score a)+↑(score (-a)))=_ at ht
  simp only [hs,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_unit a ha,
    sum_unit _ (isUnit_of_mul_isUnit_left hu),sum_unit _ (isUnit_of_mul_isUnit_right hu),
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true] at ht
  have hn : 0 < n := NeZero.pos n
  have hh : (6:ℤ)*score a = ((n:ℤ)-1)*(2*n-1) := by
    apply mul_left_cancel₀ (show (n:ℤ)≠0 by omega)
    linear_combination 3*ht - sum_energy (n := n)
  zify
  push_cast [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤2*n by omega)]
  exact hh

theorem root_bound (hn : n=2*m+1) (hm : 0<m) (a : ZMod n) (hr : a*a= -1)
    (w : List (Perm (ZMod n))) (hw : ∀ s ∈ w, s ∈ generators n m)
    (target : ∀ i, w.prod (a*i) = i) :
    (n-1)*(2*n-1) + 12*((n-2)*(m-1)) ≤ 12*w.length := by
  have hk : (-2:ZMod n)*m=1 := by
    have h : (2:ZMod n)*m+1=0 := by
      simpa only [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using ZMod.natCast_self n
    linear_combination -h
  have h2 : IsUnit (2:ZMod n) :=
    IsUnit.of_mul_eq_one (-(m:ZMod n)) (by rw [mul_neg,← neg_mul]; exact hk)
  have aux (u : ZMod n) (hu : u=a ∨ u= -a) : u*u= -1 := by
    rcases hu with rfl|rfl <;> simp [hr]
  have hs (u : ZMod n) (hu : u=a ∨ u= -a) : score a ≤ score u := by
    have := root_score u (aux u hu) h2
    have := root_score a hr h2
    omega
  have far (u : ZMod n) (hu : u=a ∨ u= -a) (b : ZMod n) :
      ∃ i, m ≤ dist ((u-1)*i+b) := by
    have h : IsUnit ((u-1)*(u+1)) := by
      rw [show (u-1)*(u+1)=u*u-1 by ring,aux u hu,show (-1:ZMod n)-1= -2 by ring]
      exact h2.neg
    obtain ⟨v,hv⟩ := isUnit_of_mul_isUnit_left h
    obtain ⟨i,hi⟩ := v.mulLeft.surjective (m-b)
    change v.val*i=_ at hi
    refine ⟨i,?_⟩
    rw [← hv,hi,sub_add_cancel,dist,ZMod.val_natCast_of_lt (by omega)]
    omega
  have hx := bound hk hm (by omega) (c := n-2) (by omega) hs far w hw target
  have := root_score a hr h2
  omega

theorem witness (hn : n=2*m+1) (hm : 0<m) (a : ZMod n) (hr : a*a= -1) :
    ∃ W : Perm (ZMod n), (∃ w : List (Perm (ZMod n)),
      (∀ s ∈ w, s ∈ generators n m) ∧ w.prod = W) ∧
      ∀ w : List (Perm (ZMod n)), (∀ s ∈ w, s ∈ generators n m) → w.prod = W →
      (n-1)*(2*n-1) + 12*((n-2)*(m-1)) ≤ 12*w.length := by
  let v : Units (ZMod n) := ⟨-a,a,by rw [neg_mul,hr,neg_neg],by rw [mul_neg,hr,neg_neg]⟩
  refine ⟨v.mulLeft, reachable hn hm _,fun w hw he => root_bound hn hm a hr w hw ?_⟩
  intro i
  rw [he]
  change -a*(a*i)=i
  rw [← mul_assoc,neg_mul,hr,neg_neg,one_mul]

theorem laplacian (hn : 1<n) (x : ZMod n) :
    energy (x+1) + energy (x-1) - 2*energy x =
      (if x=0 then 2*(n:ℤ) else 0) - 2 := by
  have h1 : (1:ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
  by_cases hx : x=0
  · rw [hx,zero_add,zero_sub,neg_energy,if_pos rfl]
    simp only [energy,ZMod.val_zero,h1,Nat.cast_one,Nat.cast_zero]
    ring
  rw [if_neg hx]
  have hp := (ZMod.val_eq_zero x).not.mpr hx
  have ht := ZMod.val_lt x
  have hv := ZMod.val_add x 1
  rw [h1] at hv
  have he : energy (x+1) = ((x.val:ℤ)+1)*(n-((x.val:ℤ)+1)) := by
    by_cases hk : x.val+1=n
    · rw [hk,Nat.mod_self] at hv
      rw [energy,hv,show (n:ℤ)=(x.val:ℤ)+1 by omega]
      simp
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    rw [energy,hv,Nat.cast_add,Nat.cast_one]
  rw [he,energy,ZMod.val_sub (by omega),h1,Nat.cast_sub (by omega),Nat.cast_one,energy]
  ring

def potential (z : ZMod n → ZMod n) (a : ZMod n) : ℤ := ∑ i, energy (a-z i)

theorem energy_max (hn : 1<n) (z : ZMod n → ZMod n) :
    (∑ i, ∑ j, energy (z i-z j)) ≤ (n:ℤ)*∑ a : ZMod n, energy a := by
  let f := potential z
  have neg : (∑ a, (f (a+1)+f (a-1)-2*f a)*f a) ≤ 0 := by
    have h (a : ZMod n) : 2*((f (a+1)+f (a-1)-2*f a)*f a) ≤
        (f (a+1))^2+(f (a-1))^2-2*(f a)^2 := by
      nlinarith [sq_nonneg (f (a+1)-f a),sq_nonneg (f (a-1)-f a)]
    have h1 : ∑ a, (f (a+1))^2 = ∑ a, (f a)^2 :=
      Equiv.sum_comp (Equiv.addRight 1) (fun a => (f a)^2)
    have h2 : ∑ a, (f (a-1))^2 = ∑ a, (f a)^2 := by
      simp_rw [sub_eq_add_neg]
      exact Equiv.sum_comp (Equiv.addRight (-1)) (fun a => (f a)^2)
    have q := sum_le_sum (s := univ) (fun a _ => h a)
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,h1,h2,← mul_sum] at q
    omega
  have val (a : ZMod n) : (f (a+1)+f (a-1)-2*f a)*f a =
      (2*(n:ℤ)) * ((∑ i, if a=z i then f a else 0) - f a) := by
    have lap : f (a+1)+f (a-1)-2*f a =
        ∑ i, ((if a=z i then 2*(n:ℤ) else 0)-2) := by
      simp only [f,potential,← sum_add_distrib,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [show a+1-z i=a-z i+1 by ring,show a-1-z i=a-z i-1 by ring,
          laplacian hn]
      simp only [sub_eq_zero]
    rw [lap,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sub_mul,sum_mul,
      mul_sub,mul_sum]
    simp_rw [ite_mul,zero_mul,mul_ite,mul_zero]
    ring
  simp_rw [val] at neg
  rw [← mul_sum,sum_sub_distrib,sum_comm] at neg
  simp only [sum_ite_eq',mem_univ,if_true] at neg
  have hh : (∑ a, f a) = (n:ℤ)*∑ a : ZMod n, energy a := by
    unfold f potential
    rw [sum_comm]
    have hr (j : ZMod n) : (∑ a, energy (a-z j))=∑ a : ZMod n, energy a := by
      simp_rw [sub_eq_add_neg]
      exact Equiv.sum_comp (Equiv.addRight (-(z j))) energy
    simp only [hr,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [hh] at neg
  change (∑ i, f (z i)) ≤ _
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right neg (by omega)

def total (P : ZMod n → ZMod n) : ℤ :=
  ∑ i, ∑ j, (↑(((↑(P i-P j).val:ℤ)-↑(i-j).val).natAbs):ℤ)

theorem uniform (P : Perm (ZMod n)) :
    (∑ i, ∑ j, energy (P i-P j)) = (n:ℤ)*∑ a : ZMod n, energy a := by
  rw [sum_comm]
  have hi (j : ZMod n) : ∑ i, energy (P i-P j) = ∑ a : ZMod n, energy a := by
    simp_rw [sub_eq_add_neg]
    exact Equiv.sum_comp (P.trans (Equiv.addRight (-P j))) energy
  simp only [hi,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

/-- Summing both orientations bounds twice the better expected crossing count. -/
theorem two_orientation_cap (hn : 1<n) (P : Perm (ZMod n)) :
    6 * min (total P) (total (fun i => -P i)) ≤
      (n:ℤ)*(n-1)*(2*n-1) := by
  have key (i j : ZMod n) : (n:ℤ) *
      ((↑(((↑(P i-P j).val:ℤ)-↑(i-j).val).natAbs):ℤ) +
       ↑(((↑(-P i- -P j).val:ℤ)-↑(i-j).val).natAbs)) =
      ((n:ℤ)^2-(if i=j then (n:ℤ)^2 else 0)) -
      2*energy (i-j) - 2*energy (P i-P j) +
      energy ((P i-i)-(P j-j)) + energy ((P i+i)-(P j+j)) := by
    have h := two_signs (P i-P j) (i-j) (by simp [sub_eq_zero])
    rw [show -P i- -P j = -(P i-P j) by ring,h,
        show P i-P j-(i-j)=P i-i-(P j-j) by ring,
        show P i-P j+(i-j)=P i+i-(P j+j) by ring]
    simp only [sub_eq_zero]
  have hs := sum_congr (s₁ := (univ:Finset (ZMod n))) rfl (fun i _ =>
    sum_congr (s₁ := (univ:Finset (ZMod n))) rfl (fun j _ => key i j))
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,sum_ite_eq,mem_univ,if_true] at hs
  have hid : (∑ i : ZMod n, ∑ j : ZMod n, energy (i-j)) =
      (n:ℤ)*∑ a : ZMod n, energy a := uniform (Equiv.refl _)
  rw [hid,uniform P] at hs
  have h1 := energy_max hn (fun i => P i-i)
  have h2 := energy_max hn (fun i => P i+i)
  have hsum := sum_energy (n := n)
  apply le_of_mul_le_mul_left _ (show 0<(n:ℤ) by omega)
  have hmin : 2*min (total P) (total (fun i => -P i)) ≤
      total P + total (fun i => -P i) := by omega
  have hmul := mul_le_mul_of_nonneg_left hmin (show 0≤(n:ℤ) by omega)
  unfold total at *
  have hmul' := congrArg (fun x : ℤ => (n:ℤ)*x) hsum
  linarith only [hmul,hmul',hs,h1,h2]

end Circular
