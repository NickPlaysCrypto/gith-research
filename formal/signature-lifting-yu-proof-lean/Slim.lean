import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

namespace Slim
open Finset
abbrev C := Fin 3
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- b stores unchanged pairs (full edges and the already inserted two-step paths).
-- The remaining links e run from s e to t e with two allowed colors.
structure Graph (V E : Type) where
  b : V → V → ℝ
  r : V → C → ℝ
  d : V → C → ℝ
  s : E → V
  t : E → V
  mask : E → C → ℝ
  two : ∀ e, ∑ k, mask e k = 2

variable (g : Graph V E) (l : ℝ)
abbrev Table (V E : Type) := (V ⊕ E) → (V ⊕ E) → C → ℝ
structure Input (V E : Type) where
  x : V → V → C → ℝ
  y : E → C → ℝ

def OK (a : Input V E) : Prop :=
  (∀ i j k, 0 ≤ a.x i j k) ∧ (∀ i j, ∑ k, a.x i j k = l * g.b i j) ∧
  (∀ e k, 0 ≤ a.y e k ∧ a.y e k ≤ l * g.mask e k) ∧
  (∀ e, ∑ k, a.y e k = l) ∧
  (∀ i k, (∑ j, a.x i j k) + (∑ e, if g.s e = i then a.y e k else 0) = l * g.r i k) ∧
  (∀ j k, (∑ i, a.x i j k) + (∑ e, if g.t e = j then a.y e k else 0) = l * g.d j k)

def pair : (V ⊕ E) → (V ⊕ E) → ℝ
  | .inl i, .inl j => g.b i j
  | .inl i, .inr e => if g.s e = i then 1 else 0
  | .inr e, .inl j => if g.t e = j then 1 else 0
  | .inr e, .inr f => if e = f then 1 else 0

def Good (w : Table V E) : Prop :=
  (∀ i j k, 0 ≤ w i j k) ∧ (∀ i j, ∑ k, w i j k = l * pair g i j) ∧
  (∀ i k, ∑ j, w i j k = l * Sum.elim g.r g.mask i k) ∧
  (∀ j k, ∑ i, w i j k = l * Sum.elim g.d g.mask j k)

def encode (a : Input V E) : Table V E
  | .inl i, .inl j, k => a.x i j k
  | .inl i, .inr e, k => if g.s e = i then a.y e k else 0
  | .inr e, .inl j, k => if g.t e = j then a.y e k else 0
  | .inr e, .inr f, k => if e = f then l * g.mask e k - a.y e k else 0

def readBack (w : Table V E) : Input V E where
  x i j k := w (.inl i) (.inl j) k
  y e k := w (.inl (g.s e)) (.inr e) k

omit [Fintype V] [Fintype E] in
theorem recover (a : Input V E) : readBack g (encode g l a) = a := by
  simp [readBack,encode]

theorem forward (a : Input V E) (h : OK g l a) : Good g l (encode g l a) := by
  rcases h with ⟨hn,hb,hp,hy,hr,hd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i|e) (j|f) k <;> simp only [encode]
    · exact hn i j k
    · split <;> [exact (hp f k).1; exact le_rfl]
    · split <;> [exact (hp e k).1; exact le_rfl]
    · split <;> [exact sub_nonneg.mpr (hp e k).2; exact le_rfl]
  · rintro (i|e) (j|f) <;> simp only [encode,pair]
    · exact hb i j
    · by_cases h : g.s f = i <;> simp [h,hy]
    · by_cases h : g.t e = j <;> simp [h,hy]
    · by_cases h : e = f
      · simp only [h, if_true, sum_sub_distrib, ← mul_sum, g.two, hy]
        linarith
      · simp [h]
  · rintro (i|e) k
    · simpa only [Fintype.sum_sum_type,encode,Sum.elim_inl] using hr i k
    · simp [Fintype.sum_sum_type,encode]
  · rintro (j|f) k
    · simpa only [Fintype.sum_sum_type,encode,Sum.elim_inl] using hd j k
    · simp [Fintype.sum_sum_type,encode]

theorem vanish (w : Table V E) (h : Good g l w) (i j : V ⊕ E) (k : C)
    (hz : pair g i j = 0) : w i j k = 0 := by
  have u := single_le_sum (s := univ) (f := w i j) (fun x _ => h.1 i j x) (mem_univ k)
  rw [h.2.1 i j,hz,mul_zero] at u
  exact le_antisymm u (h.1 i j k)

theorem unique_extension (w : Table V E) (h : Good g l w) :
    encode g l (readBack g w) = w := by
  have hs (i : V) (e : E) (k : C) :
      w (.inl i) (.inr e) k = if g.s e = i then (readBack g w).y e k else 0 := by
    split
    · subst i; rfl
    · apply vanish g l w h; simp [pair, *]
  have ht (e : E) (j : V) (k : C) :
      w (.inr e) (.inl j) k = if g.t e = j then w (.inr e) (.inl (g.t e)) k else 0 := by
    split
    · subst j; rfl
    · apply vanish g l w h; simp [pair, *]
  have hm (e f : E) (k : C) :
      w (.inr e) (.inr f) k = if e = f then w (.inr f) (.inr f) k else 0 := by
    split
    · subst e; rfl
    · apply vanish g l w h; simp [pair, *]
  have hd (f : E) (k : C) : w (.inr f) (.inr f) k = l * g.mask f k - (readBack g w).y f k := by
    have hc := h.2.2.2 (.inr f) k
    rw [Fintype.sum_sum_type] at hc
    have ha : (∑ i, w (.inl i) (.inr f) k) = (readBack g w).y f k := by
      simp_rw [hs]
      simp
    have hb : (∑ e, w (.inr e) (.inr f) k) = w (.inr f) (.inr f) k := by
      refine sum_eq_single_of_mem f (mem_univ _) ?_
      intro e _ hne
      exact (hm e f k).trans (if_neg hne)
    rw [ha,hb,Sum.elim_inr] at hc
    linarith
  funext i j k
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr f => exact (hs i f k).symm
  | inr e =>
    cases j with
    | inr f =>
      rw [hm e f k,encode]
      by_cases he : e = f
      · subst e; simp [hd]
      · simp [he]
    | inl j =>
      have hc := h.2.2.1 (.inr e) k
      rw [Fintype.sum_sum_type] at hc
      have ha : (∑ j, w (.inr e) (.inl j) k) = w (.inr e) (.inl (g.t e)) k := by
        refine sum_eq_single_of_mem (g.t e) (mem_univ _) ?_
        intro j _ hne
        exact (ht e j k).trans (if_neg (Ne.symm hne))
      have hb : (∑ f, w (.inr e) (.inr f) k) = w (.inr e) (.inr e) k := by
        refine sum_eq_single_of_mem e (mem_univ _) ?_
        intro f _ hne
        exact (hm e f k).trans (if_neg (Ne.symm hne))
      rw [ha,hb,Sum.elim_inr,hd] at hc
      rw [ht e j k,encode]
      split
      · linarith
      · rfl

theorem reflect (a : Input V E) (h : Good g l (encode g l a)) : OK g l a := by
  rcases h with ⟨hn,hb,hr,hd⟩
  refine ⟨fun i j k => hn (.inl i) (.inl j) k,fun i j => hb (.inl i) (.inl j),?_,?_,?_,?_⟩
  · intro e k
    have p := hn (.inl (g.s e)) (.inr e) k
    have q := hn (.inr e) (.inr e) k
    simp [encode] at p q
    exact ⟨p,q⟩
  · intro e
    simpa [encode,pair] using hb (.inl (g.s e)) (.inr e)
  · intro i k
    simpa only [Fintype.sum_sum_type,encode,Sum.elim_inl] using hr (.inl i) k
  · intro j k
    simpa only [Fintype.sum_sum_type,encode,Sum.elim_inl] using hd (.inl j) k

def compilation : {a // OK g l a} ≃ {w // Good g l w} where
  toFun a := ⟨encode g l a.val, forward g l a.val a.property⟩
  invFun w := ⟨readBack g w.val, reflect g l _ (by rw [unique_extension g l _ w.property]; exact w.property)⟩
  left_inv a := Subtype.ext (recover g l a.val)
  right_inv w := Subtype.ext (unique_extension g l w.val w.property)

end Slim

namespace Slim

-- Each endpoint has two two-color inputs in addition to the full edge.
-- a,b,c,d are the four incoming parameters at AB,BC,CA,BC.
def Ends (l a b c d p q r : ℝ) : Prop :=
  a+p=l ∧ l-a+b+q=l ∧ l-b+r=l ∧
  l-c+p=l ∧ d+q=l ∧ c+(l-d)+r=l ∧ p+q+r=l

theorem terminal (l x y z p q r : ℝ) :
    Ends l (l-x) z x (l-y) p q r ↔
    x+y+z=l ∧ p=x ∧ q=y ∧ r=z := by
  unfold Ends
  constructor
  · rintro ⟨u,v,w,d,e,f,g⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨u,v,w,d⟩
    repeat' apply And.intro
    all_goals linarith

theorem junction (l a b c : ℝ) :
    (a+(l-c)=l ∧ l-a+b=l ∧ l-b+c=l) ↔ (a=b ∧ b=c) := by
  constructor
  · rintro ⟨h,j,k⟩
    constructor <;> linarith
  · rintro ⟨h,j⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem complement (l x y : ℝ) : (x+y=l ∧ (l-x)+(l-y)=l) ↔ y=l-x := by
  constructor
  · rintro ⟨h,_⟩; linarith
  · intro h; constructor <;> linarith

-- Propagation over an actual connected list of links. Adj is the relation
-- of being joined by one of the selected links, in either orientation.
theorem propagate {I : Type} (adj : I → I → Prop)
    (conn : ∀ i j, Relation.ReflTransGen adj i j)
    (p : I → ℝ) (step : ∀ i j, adj i j → p i = p j) (i j : I) : p i = p j := by
  have h := conn i j
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (step _ _ e)

-- Control the three possible summands in a shifted addition in any
-- abelian group, in particular the residue group of rationals modulo 1.
theorem reorder {G : Type} [AddCommGroup G] (u v a : G) (h : a+a ≠ 0) :
    u+v ≠ 0 ∨ u+a ≠ 0 ∨ v+a ≠ 0 := by
  by_contra! f
  rcases f with ⟨f1,f2,f3⟩
  have hu := eq_neg_of_add_eq_zero_left f2
  have hv := eq_neg_of_add_eq_zero_left f3
  apply h
  rw [hu,hv, ← neg_add] at f1
  exact neg_eq_zero.mp f1

theorem close (a u t : ℝ) :
    (a+a+t=1 ∧ u+a+t=1) ↔ (u=a ∧ t=1-2*a) := by
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

end Slim

-- An abstract certificate after the allowed triangles and their lines
-- have been read off. I indexes variables and T indexes allowed triangles.
namespace Cert
variable {I T : Type}

abbrev Lit (I : Type) := I × Bool
def val (l : ℝ) (x : I → ℝ) (p : Lit I) : ℝ :=
  if p.2 then x p.1 else l - x p.1

structure Layout (I T : Type) where
  row : Lit I → Lit I → Lit I → Prop
  pair : T → T → Prop
  triple : T → T → T → Prop
  tag : T → Lit I
  root : I → T
  read : ∀ i, tag (root i) = (i,true)
  op : ∀ a b, pair a b → (tag a).1 = (tag b).1 ∧ (tag a).2 = !(tag b).2
  reach : ∀ a, Relation.ReflTransGen pair (root (tag a).1) a
  sound : ∀ a b c, triple a b c → row (tag a) (tag b) (tag c)
  cover : ∀ i j k, row i j k → ∃ a b c, triple a b c ∧ tag a = i ∧ tag b = j ∧ tag c = k

variable (s : Layout I T) (l : ℝ)
def literal (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ l) ∧
  ∀ i j k, s.row i j k → val l x i + val l x j + val l x k = l

def table (w : T → ℝ) : Prop :=
  (∀ t, 0 ≤ w t ∧ w t ≤ l) ∧
  (∀ a b, s.pair a b → w a + w b = l) ∧
  ∀ a b c, s.triple a b c → w a + w b + w c = l

def fill (x : I → ℝ) (t : T) := val l x (s.tag t)
def extract (w : T → ℝ) (i : I) := w (s.root i)

theorem left (x : I → ℝ) : extract s (fill s l x) = x := by
  funext i
  simp [extract,fill,s.read,val]

theorem flip (x : I → ℝ) (a b : T) (h : s.pair a b) :
    fill s l x a + fill s l x b = l := by
  rcases s.op a b h with ⟨u,v⟩
  unfold fill val
  rw [u,v]
  cases (s.tag b).2 <;> simp

theorem lift (x : I → ℝ) (h : literal s l x) : table s l (fill s l x) := by
  refine ⟨?_, flip s l x, fun a b c h3 => h.2 _ _ _ (s.sound a b c h3)⟩
  intro t
  have hu := h.1 (s.tag t).1
  unfold fill val
  split
  · exact hu
  · exact ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩

theorem right (w : T → ℝ) (h : table s l w) : fill s l (extract s w) = w := by
  have along (i : I) (a : T) (p : Relation.ReflTransGen s.pair (s.root i) a) :
      fill s l (extract s w) a = w a := by
    induction p with
    | refl => exact congrFun (left s l (extract s w)) i
    | @tail b c _ e ih =>
      have f := flip s l (extract s w) b c e
      have u := h.2.1 b c e
      linarith
  funext a
  exact along _ _ (s.reach a)

theorem project (w : T → ℝ) (h : table s l w) : literal s l (extract s w) := by
  refine ⟨fun i => h.1 (s.root i), ?_⟩
  intro i j k e
  obtain ⟨a,b,c,q,rfl,rfl,rfl⟩ := s.cover i j k e
  have h3 : table s l (fill s l (extract s w)) := by rw [right s l w h]; exact h
  exact h3.2.2 a b c q

def correspondence : {x // literal s l x} ≃ {w // table s l w} where
  toFun x := ⟨fill s l x.val, lift s l x.val x.property⟩
  invFun w := ⟨extract s w.val, project s l w.val w.property⟩
  left_inv x := Subtype.ext (left s l x.val)
  right_inv w := Subtype.ext (right s l w.val w.property)

end Cert
