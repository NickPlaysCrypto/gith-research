import Incidence
import Mathlib.Tactic.FinCases

/-!
A typed version of bits(S, switched), with the wiring permutation explicit.
The underlying wire endpoints are ordered for path proofs, then oriented
from left to right to produce the actual incidence data.
-/
namespace Switch.Compiler
open Equiv Switch.Incidence Switch.Incidence.Color

inductive Port where | p | y | z
  deriving DecidableEq
open Port

abbrev Slot (R : Type) := R × Port

def isY {R : Type} (i : Slot R) : Bool := decide (i.2 = y)

inductive Vertex (R : Type) where
  | src (i : Slot R) | dst (i : Slot R)
  | qs (r : R) | qt (r : R)
  | psArm (r : R) | ysArm (r : R) | ptArm (r : R) | ytArm (r : R)
  | acS (i : Slot R) | acT (i : Slot R)
  | abS (i : Slot R) | abT (i : Slot R)
  deriving DecidableEq
open Vertex

inductive Wire (R : Type) where
  | directS (r : R) | directT (r : R)
  | ps (r : R) | zs (r : R) | spQ (r : R) | ys (r : R)
  | pt (r : R) | zt (r : R) | tpQ (r : R) | yt (r : R)
  | startAC (i : Slot R) | midAC (i : Slot R) | stopAC (i : Slot R)
  | startAB (i : Slot R) | midAB (i : Slot R) | stopAB (i : Slot R)
  deriving DecidableEq
open Wire

variable {R : Type}

def head (i : Slot R) : Vertex R := if i.2 = p then qs i.1 else src i
def tail (i : Slot R) : Vertex R := if i.2 = p then qt i.1 else dst i

def left : Vertex R → Bool
  | src i | abT i => !isY i
  | dst i | abS i => isY i
  | qs _ | psArm _ | ytArm _ => false
  | qt _ | ptArm _ | ysArm _ => true
  | acS i => decide (i.2 ≠ z)
  | acT i => decide (i.2 = z)

def has : Color → Vertex R → Prop
  | x,acS _ | x,acT _ => x ≠ b
  | x,abS _ | x,abT _ => x ≠ c
  | x,psArm _ | x,ysArm _ | x,ptArm _ | x,ytArm _ => x ≠ a
  | _,_ => True

def ac : Vertex R → Slot R
  | src i | dst i | acS i | acT i | abS i | abT i => i
  | qs r | qt r | psArm r | ptArm r | ysArm r | ytArm r => (r,p)

def bc : Vertex R → R × Bool
  | src i | abS i | acS i => (i.1,false)
  | dst i | abT i | acT i => (i.1,true)
  | qs r | psArm r | ysArm r => (r,false)
  | qt r | ptArm r | ytArm r => (r,true)

variable (σ : Perm (Slot R))

def ab : Vertex R → Slot R
  | src i | abS i | abT i | acS i | acT i => i
  | dst i => σ.symm i
  | qt r => σ.symm (r,p)
  | qs r | psArm r | ptArm r | ysArm r | ytArm r => (r,p)

/-- Endpoints before orientation, indexed by the row or the outgoing slot. -/
def ends : Wire R → Vertex R × Vertex R
  | directS r => (src (r,p),qs r)
  | directT r => (dst (r,p),qt r)
  | ps r => (src (r,p),psArm r)
  | zs r => (src (r,z),psArm r)
  | spQ r => (qs r,ysArm r)
  | ys r => (src (r,y),ysArm r)
  | pt r => (dst (r,p),ptArm r)
  | zt r => (dst (r,z),ptArm r)
  | tpQ r => (qt r,ytArm r)
  | yt r => (dst (r,y),ytArm r)
  | startAC i => (head i,acS i)
  | midAC i => (acS i,acT i)
  | stopAC i => (acT i,tail i)
  | startAB i => (src i,abS i)
  | midAB i => (abS i,abT i)
  | stopAB i => (abT i,dst (σ i))

def lr (u : Wire R) : Vertex R × Vertex R :=
  let e := ends σ u
  if left e.1 then e else e.swap

def Adj (v w : Vertex R) : Prop := ∃ u, lr σ u = (v,w)

theorem oriented (ok : ∀ i, isY (σ i) = isY i) (u : Wire R) :
    left (lr σ u).1 = true ∧ left (lr σ u).2 = false := by
  have h : left (ends σ u).1 ≠ left (ends σ u).2 := by
    cases u <;> simp [ends,left,ok] <;>
      first | solve | simp [isY] | rename_i i; rcases i with ⟨r,t⟩; cases t <;>
        simp [head,tail,isY]
  unfold lr
  dsimp only
  cases a : left (ends σ u).1 <;> cases b : left (ends σ u).2 <;>
    simp_all only [Bool.false_eq_true,ne_eq,not_false_eq_true,if_true,if_false,
      Prod.fst_swap,Prod.snd_swap,and_self,not_true_eq_false]

theorem along {P : Vertex R → Vertex R → Prop}
    (swap : ∀ v w, P v w → P w v)
    (h : ∀ u, P (ends σ u).1 (ends σ u).2) :
    ∀ v w, Adj σ v w → P v w := by
  rintro v w ⟨u,e⟩
  have q : P (lr σ u).1 (lr σ u).2 := by
    unfold lr
    dsimp only
    split
    · exact h u
    · exact swap _ _ (h u)
  rw [e] at q
  exact q

def shape : Shape (Vertex R) where
  has := has
  adj := Adj σ
  root := by intro v; cases v <;> simp [has]
  common := by
    apply along σ (P:=fun v w => ¬(has b v ∧ has b w) → has c v ∧ has c w)
    · exact fun _ _ h t => (h fun e => t e.symm).symm
    · intro u
      cases u <;> simp [ends,has] <;> rename_i i <;> rcases i with ⟨r,t⟩ <;>
        cases t <;> simp [head,tail]

theorem alongAB : ∀ v w, Adj σ v w → PairAt (shape σ) a b v →
    PairAt (shape σ) a b w → ab σ v = ab σ w := by
  apply along σ (P:=fun v w => PairAt (shape σ) a b v → PairAt (shape σ) a b w →
    ab σ v = ab σ w)
  · exact fun _ _ h e d => (h d e).symm
  · intro u
    cases u <;> simp [PairAt,shape,ends,has,ab]

theorem alongAC : ∀ v w, Adj σ v w → PairAt (shape σ) a c v →
    PairAt (shape σ) a c w → ac v = ac w := by
  apply along σ (P:=fun v w => PairAt (shape σ) a c v → PairAt (shape σ) a c w →
    ac v = ac w)
  · exact fun _ _ h e d => (h d e).symm
  · intro u
    cases u <;> simp [PairAt,shape,ends,has,ac] <;>
      rename_i i <;> rcases i with ⟨r,t⟩ <;> cases t <;> simp [head,tail]

theorem alongBC : ∀ v w, Adj σ v w → PairAt (shape σ) b c v →
    PairAt (shape σ) b c w → bc v = bc w := by
  apply along σ (P:=fun v w => PairAt (shape σ) b c v → PairAt (shape σ) b c w →
    bc v = bc w)
  · exact fun _ _ h e d => (h d e).symm
  · intro u
    cases u <;> simp [PairAt,shape,ends,has,bc]


variable {σ} {x y' : Color} {v w z' : Vertex R} {k : ℕ}

def Hop (σ : Perm (Slot R)) (x y' : Color) (v w : Vertex R) : Prop :=
   ∃ i j, Adj σ i j ∧ PairAt (shape σ) x y' i ∧ PairAt (shape σ) x y' j ∧
    ((v=i ∧ w=j) ∨ (v=j ∧ w=i))

theorem flip (h : Hop σ x y' v w) : Hop σ x y' w v := by
  obtain ⟨i,j,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨i,j,h₁,h₂,h₃,?_⟩
  rcases h₄ with ⟨r,s⟩|⟨r,s⟩
  · exact Or.inr ⟨s,r⟩
  · exact Or.inl ⟨s,r⟩

theorem fromWire (u : Wire R) (h : ends σ u = (v,w))
    (l : PairAt (shape σ) x y' v) (r : PairAt (shape σ) x y' w) :
    Hop σ x y' v w := by
  by_cases o : left v = true
  · exact ⟨v,w,⟨u,by simp [lr,h,o]⟩,l,r,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨w,v,⟨u,by simp [lr,h,o]⟩,r,l,Or.inr ⟨rfl,rfl⟩⟩

def Walk (σ : Perm (Slot R)) (x y' : Color) (k : ℕ) (v w : Vertex R) : Prop :=
  ∃ p : ℕ → Vertex R, p 0 = v ∧ p k = w ∧ ∀ i, i < k → Hop σ x y' (p i) (p (i+1))

theorem stay : Walk σ x y' 0 v v :=
  ⟨fun _ => v,rfl,rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem cons (e : Hop σ x y' v w) (s : Walk σ x y' k w z') :
    Walk σ x y' (k+1) v z' := by
  obtain ⟨p,h,q,r⟩ := s
  refine ⟨fun i => match i with | 0 => v | j+1 => p j,rfl,q,?_⟩
  rintro (_|i) hi
  · change Hop σ x y' v (p 0)
    rwa [h]
  · exact r i (Nat.lt_of_succ_lt_succ hi)

theorem short (h : Walk σ x y' k v w) (m : k ≤ 5) : Short (shape σ) x y' v w := by
  obtain ⟨p,p0,pk,step⟩ := h
  exact ⟨k,p,m,p0,pk,step⟩

/-- Each AB path runs backwards from an incoming target to its preceding
    outgoing source, through the two mask-3 vertices. -/
theorem abLeft (i : Slot R) : Walk σ a b 1 (abS i) (src i) := by
  refine cons (flip (fromWire (startAB i) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]

theorem abRight (i : Slot R) : Walk σ a b 2 (abT i) (src i) := by
  refine cons (flip (fromWire (midAB i) rfl ?_ ?_)) (abLeft i) <;> simp [PairAt,shape,has]

theorem enter (i : Slot R) : Walk σ a b 3 (dst i) (src (σ.symm i)) := by
  refine cons (flip (fromWire (stopAB (σ.symm i)) ?_ ?_ ?_)) (abRight _) <;>
    simp [ends,PairAt,shape,has]

theorem nearAB (v : Vertex R) (h : PairAt (shape σ) a b v) :
    Short (shape σ) a b v (src (ab σ v)) := by
  cases v <;> simp [PairAt,shape,has] at h
  · exact short stay (by decide)
  · exact short (enter _) (by decide)
  · rename_i r
    apply short (k:=1) _ (by decide)
    refine cons (flip (fromWire (directS r) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]
  · rename_i r
    apply short (k:=4) _ (by decide)
    refine cons (flip (fromWire (directT r) rfl ?_ ?_)) (enter _) <;> simp [PairAt,shape,has]
  · exact short (abLeft _) (by decide)
  · exact short (abRight _) (by decide)

/-- Five is attained on P-to-P AC transport through both Q copies. -/
theorem bridge (i : Slot R) : Short (shape σ) a c (src i) (dst i) := by
  rcases i with ⟨r,t⟩
  cases t
  · apply short (k:=5) _ (by decide)
    refine cons (fromWire (directS r) rfl ?_ ?_)
      (cons (fromWire (startAC (r,p)) rfl ?_ ?_)
      (cons (fromWire (midAC (r,p)) rfl ?_ ?_)
      (cons (fromWire (stopAC (r,p)) rfl ?_ ?_)
      (cons (flip (fromWire (directT r) rfl ?_ ?_)) stay)))) <;>
      simp [PairAt,shape,has,tail]
  · apply short (k:=3) _ (by decide)
    refine cons (fromWire (startAC (r,y)) rfl ?_ ?_)
      (cons (fromWire (midAC (r,y)) rfl ?_ ?_)
      (cons (fromWire (stopAC (r,y)) rfl ?_ ?_) stay)) <;>
      simp [PairAt,shape,has,tail]
  · apply short (k:=3) _ (by decide)
    refine cons (fromWire (startAC (r,z)) rfl ?_ ?_)
      (cons (fromWire (midAC (r,z)) rfl ?_ ?_)
      (cons (fromWire (stopAC (r,z)) rfl ?_ ?_) stay)) <;>
      simp [PairAt,shape,has,tail]

theorem acHead (i : Slot R) : ∃ k, k ≤ 1 ∧ Walk σ a c k (head i) (src i) := by
  rcases i with ⟨r,t⟩
  cases t
  · refine ⟨1,by decide, cons (flip (fromWire (directS r) rfl ?_ ?_)) stay⟩ <;>
      simp [PairAt,shape,has,head]
  · exact ⟨0,by decide,stay⟩
  · exact ⟨0,by decide,stay⟩

theorem acInside (i : Slot R) :
    ∃ k, k ≤ 2 ∧ Walk σ a c k (acS i) (src i) := by
  obtain ⟨k,hk,h⟩ := acHead (σ:=σ) i
  refine ⟨k+1,by omega,cons (flip (fromWire (startAC i) rfl ?_ ?_)) h⟩
  · rcases i with ⟨r,t⟩; cases t <;> simp [PairAt,shape,head,has]
  · simp [PairAt,shape,has]

theorem acOutside (i : Slot R) :
    ∃ k, k ≤ 3 ∧ Walk σ a c k (acT i) (src i) := by
  obtain ⟨k,hk,h⟩ := acInside (σ:=σ) i
  refine ⟨k+1,by omega,cons (flip (fromWire (midAC i) rfl ?_ ?_)) h⟩ <;>
    simp [PairAt,shape,has]

theorem acTail (i : Slot R) :
    ∃ k, k ≤ 4 ∧ Walk σ a c k (tail i) (src i) := by
  obtain ⟨k,hk,h⟩ := acOutside (σ:=σ) i
  refine ⟨k+1,by omega,cons (flip (fromWire (stopAC i) rfl ?_ ?_)) h⟩
  · simp [PairAt,shape,has]
  · rcases i with ⟨r,t⟩; cases t <;> simp [PairAt,shape,tail,has]

theorem nearAC (v : Vertex R) (h : PairAt (shape σ) a c v) :
    Short (shape σ) a c v (src (ac v)) := by
  cases v <;> simp [PairAt,shape,has] at h
  · exact short stay (by decide)
  · rename_i i
    obtain ⟨k,hk,d⟩ := acTail (σ:=σ) i
    rcases i with ⟨r,t⟩
    cases t
    · refine short (cons (fromWire (directT r) rfl ?_ ?_) d) (by omega) <;>
        simp [PairAt,shape,has]
    · exact short d (by omega)
    · exact short d (by omega)
  · rename_i r
    obtain ⟨k,hk,d⟩ := acHead (σ:=σ) (r,p)
    exact short d (by omega)
  · rename_i r
    obtain ⟨k,hk,d⟩ := acTail (σ:=σ) (r,p)
    exact short d (by omega)
  · rename_i i
    obtain ⟨k,hk,d⟩ := acInside (σ:=σ) i
    exact short d (by omega)
  · rename_i i
    obtain ⟨k,hk,d⟩ := acOutside (σ:=σ) i
    exact short d (by omega)

theorem qsWalk (r : R) : Walk σ b c 1 (qs r) (src (r,p)) := by
  refine cons (flip (fromWire (directS r) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]

theorem qtWalk (r : R) : Walk σ b c 1 (qt r) (dst (r,p)) := by
  refine cons (flip (fromWire (directT r) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]

theorem psWalk (r : R) : Walk σ b c 1 (psArm r) (src (r,p)) := by
  refine cons (flip (fromWire (ps r) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]

theorem ptWalk (r : R) : Walk σ b c 1 (ptArm r) (dst (r,p)) := by
  refine cons (flip (fromWire (pt r) rfl ?_ ?_)) stay <;> simp [PairAt,shape,has]

theorem ysWalk (r : R) : Walk σ b c 2 (ysArm r) (src (r,p)) := by
  refine cons (flip (fromWire (spQ r) rfl ?_ ?_)) (qsWalk _) <;> simp [PairAt,shape,has]

theorem ytWalk (r : R) : Walk σ b c 2 (ytArm r) (dst (r,p)) := by
  refine cons (flip (fromWire (tpQ r) rfl ?_ ?_)) (qtWalk _) <;> simp [PairAt,shape,has]

theorem source (i : Slot R) : Short (shape σ) b c (src i) (src (i.1,p)) := by
  rcases i with ⟨r,t⟩
  cases t
  · exact short stay (by decide)
  · refine short (cons (fromWire (ys r) rfl ?_ ?_) (ysWalk _)) (by decide) <;>
      simp [PairAt,shape,has]
  · refine short (cons (fromWire (zs r) rfl ?_ ?_) (psWalk _)) (by decide) <;>
      simp [PairAt,shape,has]

theorem target (i : Slot R) : Short (shape σ) b c (dst i) (dst (i.1,p)) := by
  rcases i with ⟨r,t⟩
  cases t
  · exact short stay (by decide)
  · refine short (cons (fromWire (yt r) rfl ?_ ?_) (ytWalk _)) (by decide) <;>
      simp [PairAt,shape,has]
  · refine short (cons (fromWire (zt r) rfl ?_ ?_) (ptWalk _)) (by decide) <;>
      simp [PairAt,shape,has]

theorem nearBC (v : Vertex R) (h : PairAt (shape σ) b c v) :
    Short (shape σ) b c v (if (bc v).2 then dst ((bc v).1,p) else src ((bc v).1,p)) := by
  cases v <;> simp [PairAt,shape,has] at h
  · exact source _
  · exact target _
  · exact short (qsWalk _) (by decide)
  · exact short (qtWalk _) (by decide)
  · exact short (psWalk _) (by decide)
  · exact short (ysWalk _) (by decide)
  · exact short (ptWalk _) (by decide)
  · exact short (ytWalk _) (by decide)

theorem junction (v : Vertex R) (h : Triple (shape σ) v) :
    (ab σ v = ac v ∧ bc v = ((ac v).1,false)) ∨
    (ab σ v = σ.symm (ac v) ∧ bc v = ((ac v).1,true)) := by
  have ha := h a
  have hb := h b
  have hc := h c
  cases v <;> simp [shape,has] at ha hb hc <;> simp [ab,ac,bc]

/-- The incidence proof needs a permutation only. Preservation of the Y
    slot is used separately to put every wire in the bipartite orientation. -/
def layout (σ : Perm (Slot R)) : Layout (Vertex R) (Slot R) R where
  toShape := shape σ
  src := src
  dst := dst
  row := Prod.fst
  prev := σ.symm
  ps r := src (r,p)
  pt r := dst (r,p)
  ab := ab σ
  ac := ac
  bc := bc
  src3 := by intro _ _; exact True.intro
  dst3 := by intro _ _; exact True.intro
  enter := fun i => short (enter i) (by decide)
  source := source
  target := target
  bridge := bridge
  nearAB := nearAB
  nearAC := nearAC
  nearBC := nearBC
  alongAB := alongAB σ
  alongAC := alongAC σ
  alongBC := alongBC σ
  junction := junction

variable (σ)

theorem atSource (i : Slot R) : (layout σ).ab ((layout σ).src i) = i := rfl
theorem startMask (r : R) : PairAt (layout σ).toShape b c ((layout σ).ps r) :=
  ⟨True.intro,True.intro⟩
theorem endMask (r : R) : PairAt (layout σ).toShape b c ((layout σ).pt r) :=
  ⟨True.intro,True.intro⟩
theorem atStart (r : R) : (layout σ).bc ((layout σ).ps r) = (r,false) := rfl
theorem atEnd (r : R) : (layout σ).bc ((layout σ).pt r) = (r,true) := rfl

theorem srcInj : Function.Injective (layout σ).src := by
  intro i j h
  exact Vertex.src.inj h

theorem dstInj : Function.Injective (layout σ).dst := by
  intro i j h
  exact Vertex.dst.inj h

theorem distinct (i j : Slot R) : (layout σ).src i ≠ (layout σ).dst j :=
  by change src i ≠ dst j; simp





/-- Recover a wire from its endpoints in either orientation. The default
    value on nonedges is irrelevant. -/
def decode : Vertex R × Vertex R → Wire R
  | (qs r,src _) | (src _,qs r) => directS r
  | (qt r,dst _) | (dst _,qt r) => directT r
  | (psArm r,src (_,p)) | (src (_,p),psArm r) => ps r
  | (psArm r,src (_,z)) | (src (_,z),psArm r) => zs r
  | (ysArm r,qs _) | (qs _,ysArm r) => spQ r
  | (ysArm r,src _) | (src _,ysArm r) => ys r
  | (ptArm r,dst (_,p)) | (dst (_,p),ptArm r) => pt r
  | (ptArm r,dst (_,z)) | (dst (_,z),ptArm r) => zt r
  | (ytArm r,qt _) | (qt _,ytArm r) => tpQ r
  | (ytArm r,dst _) | (dst _,ytArm r) => yt r
  | (acS i,acT _) | (acT _,acS i) => midAC i
  | (acS i,_) | (_,acS i) => startAC i
  | (acT i,_) | (_,acT i) => stopAC i
  | (abS i,abT _) | (abT _,abS i) => midAB i
  | (abS i,_) | (_,abS i) => startAB i
  | (abT i,_) | (_,abT i) => stopAB i
  | (v,_) => directS (ac v).1

theorem decodeEnds (u : Wire R) :
    decode (ends σ u) = u ∧ decode (ends σ u).swap = u := by
  cases u <;> first | exact ⟨rfl,rfl⟩ | rename_i i; rcases i with ⟨r,t⟩; cases t <;> exact ⟨rfl,rfl⟩

theorem decodeLR (u : Wire R) : decode (lr σ u) = u := by
  unfold lr
  dsimp only
  split
  · exact (decodeEnds σ u).1
  · exact (decodeEnds σ u).2

theorem distinctWires : Function.Injective (lr σ) :=
  Function.LeftInverse.injective (decodeLR σ)

/-- The full adjacency subtype is indexed without duplication. -/
def wireEquiv :
    Wire R ≃ {e : Vertex R × Vertex R // Adj σ e.1 e.2} where
  toFun u := ⟨lr σ u,u,rfl⟩
  invFun e := decode e.1
  left_inv := decodeLR σ
  right_inv := by
    rintro ⟨⟨v,w⟩,u,e⟩
    apply Subtype.ext
    change lr σ (decode (v,w)) = (v,w)
    change lr σ u = (v,w) at e
    rw [← e,decodeLR]


/-- Side-local row numbering. The Boolean is true on the left. -/
def coordinates : Vertex R → R × Bool × Fin 12
  | src (r,p) => (r,true,0)
  | qt r => (r,true,1)
  | dst (r,y) => (r,true,2)
  | src (r,z) => (r,true,3)
  | ptArm r => (r,true,4)
  | ysArm r => (r,true,5)
  | acS (r,p) => (r,true,6)
  | acS (r,y) => (r,true,7)
  | acT (r,z) => (r,true,8)
  | abT (r,p) => (r,true,9)
  | abS (r,y) => (r,true,10)
  | abT (r,z) => (r,true,11)
  | dst (r,p) => (r,false,0)
  | qs r => (r,false,1)
  | src (r,y) => (r,false,2)
  | dst (r,z) => (r,false,3)
  | psArm r => (r,false,4)
  | ytArm r => (r,false,5)
  | acT (r,p) => (r,false,6)
  | acT (r,y) => (r,false,7)
  | acS (r,z) => (r,false,8)
  | abS (r,p) => (r,false,9)
  | abT (r,y) => (r,false,10)
  | abS (r,z) => (r,false,11)

def fromCoordinates : R × Bool × Fin 12 → Vertex R
  | (r,true,0) => src (r,p)
  | (r,true,1) => qt r
  | (r,true,2) => dst (r,y)
  | (r,true,3) => src (r,z)
  | (r,true,4) => ptArm r
  | (r,true,5) => ysArm r
  | (r,true,6) => acS (r,p)
  | (r,true,7) => acS (r,y)
  | (r,true,8) => acT (r,z)
  | (r,true,9) => abT (r,p)
  | (r,true,10) => abS (r,y)
  | (r,true,11) => abT (r,z)
  | (r,false,0) => dst (r,p)
  | (r,false,1) => qs r
  | (r,false,2) => src (r,y)
  | (r,false,3) => dst (r,z)
  | (r,false,4) => psArm r
  | (r,false,5) => ytArm r
  | (r,false,6) => acT (r,p)
  | (r,false,7) => acT (r,y)
  | (r,false,8) => acS (r,z)
  | (r,false,9) => abS (r,p)
  | (r,false,10) => abT (r,y)
  | (r,false,11) => abS (r,z)

theorem coordinateSide (v : Vertex R) : (coordinates v).2.1 = left v := by
  cases v <;> first | rfl | rename_i i; rcases i with ⟨r,t⟩; cases t <;> rfl

def vertexEquiv : Vertex R ≃ R × Bool × Fin 12 where
  toFun := coordinates
  invFun := fromCoordinates
  left_inv := by
    intro v
    cases v <;> first | rfl | rename_i i; rcases i with ⟨r,t⟩; cases t <;> rfl
  right_inv := by
    rintro ⟨r,b,j⟩
    cases b <;> fin_cases j <;> rfl

/-- Fixed enumeration of the 28 wires associated with each source row. -/
def wireNumber : Wire R → R × Fin 28
  | directS r => (r,0)
  | directT r => (r,1)
  | ps r => (r,2)
  | zs r => (r,3)
  | spQ r => (r,4)
  | ys r => (r,5)
  | pt r => (r,6)
  | zt r => (r,7)
  | tpQ r => (r,8)
  | yt r => (r,9)
  | startAC (r,p) => (r,10)
  | startAC (r,y) => (r,11)
  | startAC (r,z) => (r,12)
  | midAC (r,p) => (r,13)
  | midAC (r,y) => (r,14)
  | midAC (r,z) => (r,15)
  | stopAC (r,p) => (r,16)
  | stopAC (r,y) => (r,17)
  | stopAC (r,z) => (r,18)
  | startAB (r,p) => (r,19)
  | startAB (r,y) => (r,20)
  | startAB (r,z) => (r,21)
  | midAB (r,p) => (r,22)
  | midAB (r,y) => (r,23)
  | midAB (r,z) => (r,24)
  | stopAB (r,p) => (r,25)
  | stopAB (r,y) => (r,26)
  | stopAB (r,z) => (r,27)

def fromNumber : R × Fin 28 → Wire R
  | (r,0) => directS r
  | (r,1) => directT r
  | (r,2) => ps r
  | (r,3) => zs r
  | (r,4) => spQ r
  | (r,5) => ys r
  | (r,6) => pt r
  | (r,7) => zt r
  | (r,8) => tpQ r
  | (r,9) => yt r
  | (r,10) => startAC (r,p)
  | (r,11) => startAC (r,y)
  | (r,12) => startAC (r,z)
  | (r,13) => midAC (r,p)
  | (r,14) => midAC (r,y)
  | (r,15) => midAC (r,z)
  | (r,16) => stopAC (r,p)
  | (r,17) => stopAC (r,y)
  | (r,18) => stopAC (r,z)
  | (r,19) => startAB (r,p)
  | (r,20) => startAB (r,y)
  | (r,21) => startAB (r,z)
  | (r,22) => midAB (r,p)
  | (r,23) => midAB (r,y)
  | (r,24) => midAB (r,z)
  | (r,25) => stopAB (r,p)
  | (r,26) => stopAB (r,y)
  | (r,_) => stopAB (r,z)

def numberEquiv : Wire R ≃ R × Fin 28 where
  toFun := wireNumber
  invFun := fromNumber
  left_inv := by
    intro v
    cases v <;> first | rfl | rename_i i; rcases i with ⟨r,t⟩; cases t <;> rfl
  right_inv := by
    rintro ⟨r,j⟩
    fin_cases j <;> rfl

theorem edgeCount [Fintype R] :
    Nat.card {e : Vertex R × Vertex R // Adj σ e.1 e.2} = 28 * Fintype.card R := by
  rw [← Nat.card_congr (wireEquiv σ),Nat.card_congr (numberEquiv (R:=R)),
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem vertexCount (R : Type) [Fintype R] :
    Nat.card (Vertex R) = 24 * Fintype.card R := by
  rw [Nat.card_congr (vertexEquiv (R:=R)),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm]


/-- Each side has 12 vertices per row. -/
def sideEquiv (R : Type) (l : Bool) : {v : Vertex R // left v = l} ≃ (R × Fin 12) where
  toFun v := ((coordinates v.val).1,(coordinates v.val).2.2)
  invFun u := ⟨fromCoordinates (u.1,l,u.2),by
    rw [← coordinateSide]
    exact congrArg (fun t : R × Bool × Fin 12 => t.2.1)
      ((vertexEquiv (R:=R)).apply_symm_apply (u.1,l,u.2))⟩
  left_inv := by
    rintro ⟨v,h⟩
    apply Subtype.ext
    change fromCoordinates ((coordinates v).1,l,(coordinates v).2.2) = v
    rw [← h,← coordinateSide]
    exact (vertexEquiv (R:=R)).symm_apply_apply v
  right_inv := by
    rintro ⟨r,j⟩
    exact congrArg (fun t : R × Bool × Fin 12 => (t.1,t.2.2))
      ((vertexEquiv (R:=R)).apply_symm_apply (r,l,j))

theorem sideCount (R : Type) [Fintype R] (l : Bool) :
    Nat.card {v : Vertex R // left v = l} = 12 * Fintype.card R := by
  rw [Nat.card_congr (sideEquiv R l),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,mul_comm]

theorem lastWire (i : Slot R) :
    lr σ (stopAB i) =
      if isY i then (dst (σ i),abT i) else (abT i,dst (σ i)) := by
  cases h : isY i <;> simp [lr,ends,left,h]

/-- A changed target cannot be reintroduced by another wire. -/
theorem wireCommon (τ : Perm (Slot R)) (u : Wire R) :
    Adj τ (lr σ u).1 (lr σ u).2 ↔ lr τ u = lr σ u := by
  constructor
  · rintro ⟨v,h⟩
    change lr τ v = lr σ u at h
    have d := congrArg decode h
    rw [decodeLR,decodeLR] at d
    subst v
    exact h
  · exact fun h => ⟨u,h⟩

theorem wireChange (τ : Perm (Slot R)) (u : Wire R) :
    lr τ u ≠ lr σ u ↔ ∃ i, u = stopAB i ∧ τ i ≠ σ i := by
  cases u
  case stopAB i =>
    rw [lastWire,lastWire]
    cases h : isY i <;> simp
  all_goals simp [lr,ends]; rfl

variable [DecidableEq R]

/-- Joining two cycles by swapping targets of their outgoing slots. -/
def switch (i j : Slot R) : Perm (Slot R) :=
  (Equiv.swap i j).trans σ

theorem switchPreserves (ok : ∀ i, isY (σ i) = isY i)
    (i j : Slot R) (same : isY i = isY j) (k : Slot R) :
    isY (switch σ i j k) = isY k := by
  simp only [switch,Equiv.trans_apply,ok]
  by_cases h : k = i
  · subst k; simp [same]
  by_cases e : k = j
  · subst k; simp [same]
  rw [Equiv.swap_apply_of_ne_of_ne h e]

theorem changeExactly (i j : Slot R) (ne : i ≠ j) (v w : Vertex R) :
    (Adj σ v w ∧ ¬ Adj (switch σ i j) v w) ↔
      (v,w) = lr σ (stopAB i) ∨ (v,w) = lr σ (stopAB j) := by
  have cut : ∀ k, switch σ i j k ≠ σ k ↔ k=i ∨ k=j := by
    intro k
    simp only [switch,Equiv.trans_apply,ne_eq,Equiv.apply_eq_iff_eq]
    by_cases h : k = i
    · subst k; simp [Ne.symm ne]
    by_cases e : k = j
    · subst k; simp [ne]
    rw [Equiv.swap_apply_of_ne_of_ne h e]
    simp [h,e]
  have diff (u : Wire R) :
      ¬ Adj (switch σ i j) (lr σ u).1 (lr σ u).2 ↔
      u=stopAB i ∨ u=stopAB j := by
    rw [wireCommon,← ne_eq,wireChange]
    constructor
    · rintro ⟨k,rfl,h⟩
      rcases (cut k).mp h with rfl|rfl <;> simp
    · rintro (rfl|rfl)
      · exact ⟨_,rfl,(cut _).mpr (Or.inl rfl)⟩
      · exact ⟨_,rfl,(cut _).mpr (Or.inr rfl)⟩
  constructor
  · rintro ⟨⟨u,h⟩,g⟩
    have m := (diff u).mp (by rw [h]; exact g)
    rcases m with rfl|rfl
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro h
    rcases h with h|h
    · exact ⟨⟨_,h.symm⟩,by
        have q := (diff (stopAB i)).mpr (Or.inl rfl)
        rwa [← h] at q⟩
    · exact ⟨⟨_,h.symm⟩,by
        have q := (diff (stopAB j)).mpr (Or.inr rfl)
        rwa [← h] at q⟩


theorem switchBack (i j : Slot R) : switch (switch σ i j) i j = σ := by
  apply Equiv.ext
  intro k
  simp [switch]

/-- The switch removes one matching and inserts the other matching of
    precisely this 2 by 2 rectangle. Both left and both right endpoints
    are distinct. -/
theorem rectangle (i j : Slot R) (ne : i ≠ j) (yi : isY i = true) (yj : isY j = true) :
    let τ := switch σ i j
    dst (σ i) ≠ dst (σ j) ∧ abT i ≠ abT j ∧
    (∀ v w, (Adj σ v w ∧ ¬ Adj τ v w) ↔
      (v,w) = (dst (σ i),abT i) ∨ (v,w) = (dst (σ j),abT j)) ∧
    (∀ v w, (Adj τ v w ∧ ¬ Adj σ v w) ↔
      (v,w) = (dst (σ j),abT i) ∨ (v,w) = (dst (σ i),abT j)) := by
  dsimp only
  refine ⟨by simp [ne],by simp [ne],?_,?_⟩
  · intro v w
    rw [changeExactly σ i j ne,lastWire,lastWire,if_pos yi,if_pos yj]
  · intro v w
    have h := changeExactly (switch σ i j) i j ne v w
    rw [switchBack,lastWire,lastWire,if_pos yi,if_pos yj] at h
    simpa [switch] using h



variable (τ : Perm (Slot R))

def neighbors : Vertex R → Finset (Vertex R)
  | src (r,p) => {qs r,psArm r,abS (r,p)}
  | src (r,y) => {ysArm r,acS (r,y),abS (r,y)}
  | src (r,z) => {psArm r,acS (r,z),abS (r,z)}
  | dst (r,p) => {qt r,ptArm r,abT (σ.symm (r,p)),abT (τ.symm (r,p))}
  | dst (r,y) => {ytArm r,acT (r,y),abT (σ.symm (r,y)),abT (τ.symm (r,y))}
  | dst (r,z) => {ptArm r,acT (r,z),abT (σ.symm (r,z)),abT (τ.symm (r,z))}
  | qs r => {src (r,p),ysArm r,acS (r,p)}
  | qt r => {dst (r,p),ytArm r,acT (r,p)}
  | psArm r => {src (r,p),src (r,z)}
  | ptArm r => {dst (r,p),dst (r,z)}
  | ysArm r => {qs r,src (r,y)}
  | ytArm r => {qt r,dst (r,y)}
  | acS i => {head i,acT i}
  | acT i => {tail i,acS i}
  | abS i => {src i,abT i}
  | abT i => {abS i,dst (σ i),dst (τ i)}

theorem degreeBound (v : Vertex R) : (neighbors σ τ v).card ≤ 4 := by
  unfold neighbors
  split <;> repeat' first
    | apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
    | simp

theorem unionNeighbors (ρ : Perm (Slot R)) (alt : ρ = σ ∨ ρ = τ) :
    ∀ v w, Adj ρ v w → w ∈ neighbors σ τ v ∧ v ∈ neighbors σ τ w := by
  apply along ρ (P:=fun v w => w ∈ neighbors σ τ v ∧ v ∈ neighbors σ τ w)
  · exact fun _ _ h => h.symm
  intro u
  cases u
  case stopAB i =>
    have t : ∀ k, abT (ρ.symm k) ∈ neighbors σ τ (dst k) := by
      rintro ⟨r,j⟩
      rcases alt with rfl | rfl <;> cases j <;> simp [neighbors]
    refine ⟨?_,?_⟩
    · rcases alt with rfl | rfl <;> simp [ends,neighbors]
    · simpa only [ends,Equiv.symm_apply_apply] using t (ρ i)
  all_goals first
    | solve | simp [ends,neighbors]
    | rename_i i; rcases i with ⟨r,j⟩; cases j <;> simp [ends,neighbors,head,tail]

theorem unionDegree (v : Vertex R) (s : Finset (Vertex R))
    (edges : ∀ w ∈ s, Adj σ v w ∨ Adj σ w v ∨ Adj τ v w ∨ Adj τ w v) :
    s.card ≤ 4 := by
  refine (Finset.card_le_card ?_).trans (degreeBound σ τ v)
  intro w hw
  have l := unionNeighbors σ τ σ (Or.inl rfl)
  have r := unionNeighbors σ τ τ (Or.inr rfl)
  rcases edges w hw with e|e|e|e
  · exact (l _ _ e).1
  · exact (l _ _ e).2
  · exact (r _ _ e).1
  · exact (r _ _ e).2
end Switch.Compiler
