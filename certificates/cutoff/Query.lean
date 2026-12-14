import Charge
import SplitBound
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

theorem pad_can {d m p h H : ℕ} (f : Can d m p h) (b : h ≤ H) : Can d m p H := by
  obtain ⟨n,U,P,pu,u,p,s,k,ok⟩ := f
  exact ⟨n,U,P,pu,u,p,s,k.trans b,ok⟩

def Poss (d m p h a b : ℕ) : Prop :=
  Can d (m-a-b) (p-a) h ∧
  size d m p - size d (m-a-b) (p-a) ≤ 2^h ∧
  (p=m → Can d m (a+b) h) ∧
  (0<a → Can (d-1) (m-1) (m-1) (charge h a)) ∧
  (0<b → Can (d-1) (m-1) p (charge h b)) ∧
  (a<p → Can (d-1) (m-1) (a+b) (charge h (p-a)))

theorem infer {d m p h : ℕ} (f : Can d m p (h+1)) (hd : 0 < d) :
    Can d m p h ∨ ∃ a ≤ p, ∃ b ≤ m-p, 0 < a+b ∧ Poss d m p h a b := by
  obtain ⟨n,U,P,pu,rfl,rfl,g⟩ := f
  obtain ⟨Q,qu,l,r⟩ := split_pool g
  by_cases z : Q = ∅
  · subst Q
    simp only [sdiff_empty] at l
    exact Or.inl ⟨n,U,P,pu,rfl,rfl,l⟩
  have hp : 0 < Q.card := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
  have eq := card_sdiff_add_card_inter Q P
  rw [inter_comm] at eq
  have sub : Q \ P ⊆ U \ P := sdiff_subset_sdiff qu Subset.rfl
  have b := card_le_card sub
  rw [card_sdiff_of_subset pu] at b
  have a : (P ∩ Q).card ≤ P.card := card_le_card inter_subset_left
  have c : (U \ Q).card = U.card - (P ∩ Q).card - (Q \ P).card := by
    rw [card_sdiff_of_subset qu]; omega
  have e : (P \ Q).card = P.card - (P ∩ Q).card := by
    have := card_sdiff_add_card_inter P Q
    omega
  have w : (P ∩ Q).card + (Q \ P).card = Q.card := by omega
  refine Or.inr ⟨_,a,_,b,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [← c, ← e]
    exact pool_avoid pu l
  · rw [← c, ← e]
    exact hit_bound pu r
  · rw [w]
    exact hit_full pu qu r
  · exact fixed_two r hd pu
  · exact fixed_one r hd pu qu
  · rw [w, ← e]
    intro lt
    exact fixed_one (reverse_hits r) hd qu pu (by omega)

theorem query {d m p h : ℕ} (f : Can d m p (h+1)) (hd : 0 < d) (hc : 1 < size d m p) :
    ∃ a ≤ p, ∃ b ≤ m-p, 0 < a+b ∧ Poss d m p h a b := by
  induction h with
  | zero =>
    rcases infer f hd with bad | good
    · have t := size_bound bad; omega
    · exact good
  | succ h ih =>
    rcases infer f hd with bad | good
    · obtain ⟨a,ha,b,hb,z,x,y,c,i,j,k⟩ := ih bad
      have monot (r : ℕ) : charge h r ≤ charge (h+1) r := by unfold charge; split <;> omega
      exact ⟨a,ha,b,hb,z,pad_can x (by omega),y.trans (Nat.pow_le_pow_right (by decide) (by omega)),
        fun e => pad_can (c e) (by omega),fun e => pad_can (i e) (monot _),
        fun e => pad_can (j e) (monot _),fun e => pad_can (k e) (monot _)⟩
    · exact good

abbrev Row := ℕ × ℕ × ℕ × ℕ
def sound (book : List Row) := ∀ x ∈ book, ¬ Can x.1 x.2.1 x.2.2.1 x.2.2.2
theorem start : sound [] := by simp [sound]
theorem add {d m p h : ℕ} {book : List Row}
    (a : ¬ Can d m p h) (t : sound book) : sound ((d,m,p,h)::book) := by
  rintro x hx
  rcases List.mem_cons.mp hx with rfl | e
  · exact a
  · exact t x e

def pop (d m p : ℕ) := bin m d - bin (m-p) d
theorem pop_eq (d m p : ℕ) : pop d m p = size d m p := by simp [pop,size,bin_eq]

def ruled (book : List Row) (d m p h : ℕ) : Bool :=
  decide (2^h < pop d m p) || book.contains (d,m,p,h)

theorem live {book : List Row} (hs : sound book) {d m p h : ℕ} (f : Can d m p h) :
    ruled book d m p h = false := by
  have notin : (d,m,p,h) ∉ book := fun w => hs _ w f
  have b := size_bound f
  simp [ruled,pop_eq,notin,not_lt.mpr b]

def failQuery (s : List Row) (d m p h a b : ℕ) : Bool :=
  (a+b == 0) ||
  decide (2^h < pop d m p - pop d (m-a-b) (p-a)) ||
  ruled s d (m-a-b) (p-a) h ||
  (p == m && ruled s d m (a+b) h) ||
  (decide (0<a) && ruled s (d-1) (m-1) (m-1) (charge h a)) ||
  (decide (0<b) && ruled s (d-1) (m-1) p (charge h b)) ||
  (decide (a<p) && ruled s (d-1) (m-1) (a+b) (charge h (p-a)))

theorem fail_incompatible {s : List Row} (hs : sound s) {d m p h a b : ℕ}
    (pos : 0 < a+b) (f : Poss d m p h a b) (bad : failQuery s d m p h a b = true) : False := by
  obtain ⟨no,cap,full,both,outside,other⟩ := f
  simp only [failQuery,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,pop_eq] at bad
  rcases bad with (((((z | c) | e) | ⟨eq,yes⟩) | ⟨lt,u⟩) | ⟨lt,u⟩) | ⟨lt,u⟩
  · omega
  · omega
  · simp [live hs no] at e
  · simp [live hs (full eq)] at yes
  · simp [live hs (both lt)] at u
  · simp [live hs (outside lt)] at u
  · simp [live hs (other lt)] at u

def testRow (s : List Row) (d m p H : ℕ) : Bool :=
  decide (0 < d ∧ 1 < pop d m p ∧ 0 < H) &&
    (List.range (p+1)).all fun a => (List.range (m-p+1)).all fun b => failQuery s d m p (H-1) a b

theorem verify_row {s : List Row} (hs : sound s) {d m p H : ℕ}
    (v : testRow s d m p H = true) : ¬ Can d m p H := by
  intro f
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq,pop_eq] at v
  obtain ⟨⟨hd,hc,hp⟩,all⟩ := v
  obtain _|h := H
  · omega
  obtain ⟨a,ha,b,hb,z,pq⟩ := query f hd hc
  have t := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  have j := List.all_eq_true.mp t b (List.mem_range.mpr (by omega))
  exact fail_incompatible hs z pq j
end GroupCutoff.Strategy

namespace GroupCutoff.Strategy
open Cut

theorem from_weight {d m h : ℕ} (q : ℕ)
    (cert : decide (0 < d ∧ d < m ∧ h < m-1 ∧ q < d ∧ 2^h < fastW d m q) = true) :
    ¬ Can d m m h := by
  intro f
  obtain ⟨hd,lt,hh,qd,z⟩ := of_decide_eq_true cert
  have w := weight_bound (pool_full f hd) lt hh q qd
  rw [fast d m q lt.le] at w
  omega

theorem combine_two {d m h : ℕ}
    (cert : decide (1 < d ∧ d < m ∧ 2 ≤ h) = true)
    (neg : ¬ Can d (m-1) (m-1) (h-1)) (pos : ¬ Can (d-1) (m-1) (m-1) (h-2)) :
    ¬ Can d m m h := by
  obtain ⟨hd,dm,hh⟩ := of_decide_eq_true cert
  intro f
  have a := pool_full f (by omega)
  suffices ∀ k ≤ h, Fits d m k → False from this h le_rfl a
  intro k
  induction k with
  | zero =>
    intro _ s
    have := depth_pos s (by omega) dm
    omega
  | succ k ih =>
    intro le s
    rcases branches s hd dm with b | ⟨b,_⟩ | ⟨_,b⟩
    · exact ih (by omega) b
    · exact neg (pad_can (full_pool b) (by omega))
    · exact pos (pad_can (full_pool b) (by omega))

theorem direct {d m h : ℕ} (bad : decide (2^h < pop d m m) = true) : ¬ Can d m m h := by
  intro f
  have a := of_decide_eq_true bad
  rw [pop_eq] at a
  exact (not_lt_of_ge (size_bound f)) a

theorem finish {d m : ℕ} (c : ¬ Can d m m (m-2)) : Exact d m := by
  apply optimal
  intro s ok
  by_contra! bad
  exact c (full_pool ⟨m,Finset.univ,s,by simp,by omega,fun A _ ha => ok A ha⟩)
end GroupCutoff.Strategy
