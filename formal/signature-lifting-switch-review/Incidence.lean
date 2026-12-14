import Contractible

/-!
A certificate for an arbitrary three-colour incidence graph. Each geometric
condition is purely combinatorial. Neither flatness nor repair is a field
of the certificate. Positions are outgoing slots and rows are occurrences.
-/
namespace Switch.Incidence
open Equiv Switch.Amplify Switch.Contractible
noncomputable section

inductive Color where | a | b | c
  deriving DecidableEq
open Color

variable {V S R α : Type}

structure Shape (V : Type) where
  has : Color → V → Prop
  adj : V → V → Prop
  root : ∀ v, ¬ has b v → has a v ∧ has c v
  common : ∀ v w, adj v w → ¬ (has b v ∧ has b w) → has c v ∧ has c w

def PairAt (D : Shape V) (x y : Color) (v : V) : Prop := D.has x v ∧ D.has y v

def Triple (D : Shape V) (v : V) : Prop := ∀ x, D.has x v

def Short (D : Shape V) (x y : Color) (v w : V) : Prop :=
  ∃ (k : ℕ) (p : ℕ → V), k ≤ 5 ∧ p 0 = v ∧ p k = w ∧
    ∀ i, i < k → ∃ u z, D.adj u z ∧ PairAt D x y u ∧ PairAt D x y z ∧
      ((p i = u ∧ p (i+1) = z) ∨ (p i = z ∧ p (i+1) = u))

structure Layout (V S R : Type) extends Shape V where
  src : S → V
  dst : S → V
  row : S → R
  prev : S → S
  ps : R → V
  pt : R → V
  ab : V → S
  ac : V → S
  bc : V → R × Bool
  src3 : ∀ i, Triple toShape (src i)
  dst3 : ∀ i, Triple toShape (dst i)
  enter : ∀ i, Short toShape a b (dst i) (src (prev i))
  source : ∀ i, Short toShape b c (src i) (ps (row i))
  target : ∀ i, Short toShape b c (dst i) (pt (row i))
  bridge : ∀ i, Short toShape a c (src i) (dst i)
  nearAB : ∀ v, PairAt toShape a b v → Short toShape a b v (src (ab v))
  nearAC : ∀ v, PairAt toShape a c v → Short toShape a c v (src (ac v))
  nearBC : ∀ v, PairAt toShape b c v →
    Short toShape b c v (if (bc v).2 then pt (bc v).1 else ps (bc v).1)
  alongAB : ∀ v w, adj v w → PairAt toShape a b v → PairAt toShape a b w → ab v = ab w
  alongAC : ∀ v w, adj v w → PairAt toShape a c v → PairAt toShape a c w → ac v = ac w
  alongBC : ∀ v w, adj v w → PairAt toShape b c v → PairAt toShape b c w → bc v = bc w
  junction : ∀ v, Triple toShape v →
    (ab v = ac v ∧ bc v = (row (ac v),false)) ∨
    (ab v = prev (ac v) ∧ bc v = (row (ac v),true))

structure Field (V α : Type) where
  sp : Color → V → Perm α
  lr : V → V → Perm α

def tr (f : Field V α) (x y : Color) (v : V) := f.sp x v * (f.sp y v)⁻¹

def Flat (D : Shape V) (f : Field V α) : Prop :=
  ∀ v w, D.adj v w → ∀ x, D.has x v → D.has x w → f.sp x v * f.lr v w = f.sp x w

variable [Fintype α] [DecidableEq α] [Nonempty α]
variable {D : Shape V} {f : Field V α} {ε H M : ℝ}

def Faces (D : Shape V) (f : Field V α) (ε : ℝ) : Prop :=
  ∀ v w, D.adj v w → ∀ x, D.has x v → D.has x w →
    hamming (f.sp x v * f.lr v w) (f.sp x w) ≤ ε

def Close (D : Shape V) (f g : Field V α) (ε : ℝ) : Prop :=
  (∀ x v, D.has x v → hamming (f.sp x v) (g.sp x v) ≤ ε) ∧
  (∀ v w, D.adj v w → hamming (f.lr v w) (g.lr v w) ≤ ε)

theorem transport {x y : Color} {v w : V} (hF : Faces D f ε)
    (he : 0 ≤ ε) (q : Short D x y v w) : hamming (tr f x y v) (tr f x y w) ≤ 10*ε := by
  obtain ⟨k,p,hk,hv,hw,path⟩ := q
  have bound (i : ℕ) (hi : i < k) :
      hamming (tr f x y (p i)) (tr f x y (p (i+1))) ≤ 2*ε := by
    obtain ⟨u,z,ad,hu,hz,orient⟩ := path i hi
    have t := edgeTransport (hF u z ad x hu.1 hz.1) (hF u z ad y hu.2 hz.2)
    rcases orient with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
    · rw [a₁,a₂]; exact t
    · rw [a₁,a₂,hamming_symm]; exact t
  have t := segment (n:=k) (fun _ => tr f x y (p 0)) (fun i => tr f x y (p i))
    (h:=2*ε) rfl (fun i hi => (hamming_tri _ _ _).trans (add_le_add_right (bound i hi) _))
  rw [hv,hw] at t
  have k5 : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  nlinarith only [t,k5,he]

variable (P : Layout V S R)
def out (f : Field V α) (i : S) := tr f a b (P.src i)
def base (f : Field V α) (r : R) := tr f b c (P.ps r)
def dest (f : Field V α) (r : R) := tr f b c (P.pt r)
def observed (f : Field V α) (r : R) := dest P f r * (base P f r)⁻¹

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem concat (v : V) : tr f a b v * tr f b c v = tr f a c v := by
  simp [tr,mul_assoc]

theorem step (faces : Faces P.toShape f ε) (he : 0 ≤ ε)
    (X : R → Perm α) (letters : ∀ r, hamming (observed P f r) (X r) ≤ ε) (i : S) :
    hamming (out P f i) (out P f (P.prev i) * X (P.row i)) ≤ 41*ε := by
  apply rowStep (transport faces he (P.enter i)) (transport faces he (P.source i))
    (transport faces he (P.target i)) _ (letters (P.row i))
  rw [show out P f i = tr f a b (P.src i) from rfl,concat,concat]
  exact transport faces he (P.bridge i)

variable (f : Field V α) (Y : R → Perm α) (Z : S → Perm α)

def BC (p : R × Bool) := if p.2 then Y p.1 * base P f p.1 else base P f p.1

def AC (i : S) := Z i * base P f (P.row i)

open Classical in
def newSpoke : Color → V → Perm α
  | a,v => if P.has b v then Z (P.ab v) * f.sp b v else AC P f Z (P.ac v) * f.sp c v
  | b,v => f.sp b v
  | c,v => if P.has b v then (BC P f Y (P.bc v))⁻¹ * f.sp b v else f.sp c v

open Classical in
def repair : Field V α where
  sp := newSpoke P f Y Z
  lr v w := let x := if P.has b v ∧ P.has b w then b else c
            (newSpoke P f Y Z x v)⁻¹ * newSpoke P f Y Z x w

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem reAB (v : V) (hb : P.has b v) :
    tr (repair P f Y Z) a b v = Z (P.ab v) := by
  simp [tr,repair,newSpoke,hb]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem reBC (v : V) (hb : P.has b v) :
    tr (repair P f Y Z) b c v = BC P f Y (P.bc v) := by
  simp [tr,repair,newSpoke,hb]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem reAC (exactStep : ∀ i, Z i = Z (P.prev i) * Y (P.row i))
    (v : V) (ha : P.has a v) (hc : P.has c v) :
    tr (repair P f Y Z) a c v = AC P f Z (P.ac v) := by
  by_cases hb : P.has b v
  · rw [← concat, reAB P f Y Z v hb, reBC P f Y Z v hb]
    have hv : Triple P.toShape v := by intro t; cases t <;> assumption
    rcases P.junction v hv with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [h1,h2,BC,AC]
    · rw [h1,h2]; simp only [BC,ite_true,AC,← mul_assoc,← exactStep]
  · simp [tr,repair,newSpoke,hb]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem flatRepair (exactStep : ∀ i, Z i = Z (P.prev i) * Y (P.row i)) :
    Flat P.toShape (repair P f Y Z) := by
  intro v w adj x vx wx
  let g := repair P f Y Z
  have eq (u : Color) (vu : P.has u v) (wu : P.has u w) :
      tr g x u v = tr g x u w := by
    have ab (av : P.has a v) (aw : P.has a w) (bv : P.has b v) (bw : P.has b w) :
        tr g a b v = tr g a b w := by
      rw [reAB _ _ _ _ _ bv,reAB _ _ _ _ _ bw,P.alongAB v w adj ⟨av,bv⟩ ⟨aw,bw⟩]
    have ac (av : P.has a v) (aw : P.has a w) (cv : P.has c v) (cw : P.has c w) :
        tr g a c v = tr g a c w := by
      rw [reAC _ _ _ _ exactStep v av cv,reAC _ _ _ _ exactStep w aw cw,
        P.alongAC v w adj ⟨av,cv⟩ ⟨aw,cw⟩]
    have bc (bv : P.has b v) (bw : P.has b w) (cv : P.has c v) (cw : P.has c w) :
        tr g b c v = tr g b c w := by
      rw [reBC _ _ _ _ _ bv,reBC _ _ _ _ _ bw,P.alongBC v w adj ⟨bv,cv⟩ ⟨bw,cw⟩]
    have flip (u t : Color) (h : tr g u t v = tr g u t w) : tr g t u v = tr g t u w := by
      simpa [tr] using congrArg Inv.inv h
    cases x <;> cases u
    · simp [tr]
    · exact ab vx wx vu wu
    · exact ac vx wx vu wu
    · exact flip _ _ (ab vu wu vx wx)
    · simp [tr]
    · exact bc vx wx vu wu
    · exact flip _ _ (ac vu wu vx wx)
    · exact flip _ _ (bc vu wu vx wx)
    · simp [tr]
  have compute (u : Color) (vu : P.has u v) (wu : P.has u w) :
      g.sp x v * ((g.sp u v)⁻¹ * g.sp u w) = g.sp x w := by
    rw [← sameEdge (eq u vu wu), mul_inv_cancel_left]
  change g.sp x v * g.lr v w = g.sp x w
  by_cases hb : P.has b v ∧ P.has b w
  · simpa only [g,repair,if_pos hb] using compute b hb.1 hb.2
  · have hc := P.common v w adj hb
    simpa only [g,repair,if_neg hb] using compute c hc.1 hc.2


theorem closeRepair (he : 0 ≤ ε) (hh : ε ≤ H) (large : H ≤ M)
    (faces : Faces P.toShape f ε)
    (bcBound : ∀ r, hamming (dest P f r) (Y r * base P f r) ≤ H)
    (abBound : ∀ i, hamming (out P f i) (Z i) ≤ M) :
    Close P.toShape f (repair P f Y Z) (41*ε + 2*M) := by
  have near (x : Color) (v : V) (hx : P.has x v) :
      hamming (f.sp x v) (newSpoke P f Y Z x v) ≤ M + 20*ε := by
    cases x with
    | a =>
      by_cases hb : P.has b v
      · simp only [newSpoke,if_pos hb,spoke]
        change hamming (tr f a b v) (Z (P.ab v)) ≤ _
        have t := transport faces he (P.nearAB v ⟨hx,hb⟩)
        apply (hamming_tri _ (out P f (P.ab v)) _).trans
        exact (add_le_add t (abBound _)).trans (by linarith)
      · have hc := (P.root v hb).2
        simp only [newSpoke,if_neg hb,spoke]
        let i := P.ac v
        have t := transport faces he (P.nearAC v ⟨hx,hc⟩)
        have s := transport faces he (P.source i)
        have u := productDistance (out P f i) (tr f b c (P.src i))
          (Z i) (base P f (P.row i))
        rw [out,concat] at u
        apply (hamming_tri (tr f a c v) (tr f a c (P.src i)) (AC P f Z i)).trans
        exact (add_le_add t (u.trans (add_le_add (abBound i) s))).trans (by linarith)
    | b => simp only [newSpoke,hamming_self]; linarith
    | c =>
      by_cases hb : P.has b v
      · simp only [newSpoke,if_pos hb,spoke]
        have eq : f.sp c v * (f.sp b v)⁻¹ = (tr f b c v)⁻¹ := by simp [tr]
        rw [eq,inverseDistance]
        have t := transport faces he (P.nearBC v ⟨hb,hx⟩)
        by_cases bj : (P.bc v).2 = true
        · simp only [BC,if_pos bj] at *
          exact ((hamming_tri _ (dest P f (P.bc v).1) _).trans
            (add_le_add t (bcBound _))).trans (by linarith)
        · simp only [BC,if_neg bj] at *
          exact t.trans (by linarith)
      · simp only [newSpoke,if_neg hb,hamming_self]; linarith
  constructor
  · intro x v hv
    exact (near x v hv).trans (by linarith)
  · intro v w h
    have aux (x : Color) (hx : P.has x v) (hy : P.has x w) :
        hamming (f.lr v w) ((newSpoke P f Y Z x v)⁻¹ * newSpoke P f Y Z x w) ≤
        41*ε + 2*M :=
      (edgeBound _ _ _ _ _ (faces v w h x hx hy) (near x v hx) (near x w hy)).trans
        (by linarith)
    by_cases hb : P.has b v ∧ P.has b w
    · simpa only [repair,if_pos hb] using aux b hb.1 hb.2
    · have hc := P.common v w h hb
      simpa only [repair,if_neg hb] using aux c hc.1 hc.2
end
end Switch.Incidence
