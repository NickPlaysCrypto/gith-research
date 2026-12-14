import Assembly
import DiskGeometry

/-!
The faces-only theorem in the original graph plus unfolded disks. Each input
shares the literal boundary labels, including repeated old visits. All steps
are B,u,X,v,B with X equal to A or C. An inverse interchanges u and v.
-/
namespace Switch.Gluing
open Switch.Incidence Switch.Incidence.Color Switch.Assembly Switch.Repair
open Switch.Presentation Switch.Amplify Switch.Contractible Switch.DiskGeometry Equiv
noncomputable section
variable {V S R α ι κ J : Type} {P : Layout V S R} {K : Set (FreeGroup κ)}
    {j : Bool} {L n : ℕ} {δ η : ℝ} {D : Plan P K j ι J L n}

structure Anchors (D : Plan P K j ι J L n) where
  atSource : ∀ i, P.ab (P.src i) = i
  startMask : ∀ r, PairAt P.toShape b c (P.ps r)
  endMask : ∀ r, PairAt P.toShape b c (P.pt r)
  atStart : ∀ r, P.bc (P.ps r) = (r,false)
  atEnd : ∀ r, P.bc (P.pt r) = (r,true)
  name : R → Letter (ι ⊕ κ) J
  pos : R → Bool
  code : ∀ r, D.word r = if pos r then FreeGroup.of (name r) else (FreeGroup.of (name r))⁻¹
  first : ∀ r, D.word (D.rep (name r)) = FreeGroup.of (name r)
  sign : ∀ r, r = D.rep (name r) → pos r = true

inductive Test (B : Anchors D) where
  | comparison (r : R) (other : r ≠ D.rep (B.name r))
  | restart (i : S) (h : D.reset i)
  | checkpoint (k : ℕ) (hk : 0 < k) (hk' : k ≤ n)

variable {B : Anchors D}
def size : Test B → ℕ
  | .comparison .. => 8
  | .restart .. => 4
  | .checkpoint .. => 12

def four (f : Field V α) (x : Color) (u v : V) : ℕ → Perm α
  | 0 => f.sp b u
  | 1 => (f.sp x u)⁻¹
  | 2 => f.sp x v
  | _ => (f.sp b v)⁻¹

def join4 (p q : ℕ → Perm α) (i : ℕ) := if i < 4 then p i else q (i-4)

def border (f : Field V α) : Test B → ℕ → Perm α
  | .comparison r _ =>
    let t := D.rep (B.name r)
    join4 (four f c (P.pt r) (P.ps r))
      (if B.pos r then four f c (P.ps t) (P.pt t) else four f c (P.pt t) (P.ps t))
  | .restart i _ => four f a (P.src (D.root i)) (P.src i)
  | .checkpoint k _ _ =>
    let y := fun t => P.src (D.raw t)
    join4 (four f a (y (7+10*k)) (y 7))
      (join4 (four f a (y 5) (y (5+10*k))) (four f a (y 3) (y (3+10*k))))

def value (f : Field V α) : Test B → Perm α
  | .comparison r _ => observed P f r * (Xrow D f r)⁻¹
  | .restart i _ => (out P f (D.root i))⁻¹ * out P f i
  | .checkpoint k _ _ => Tagged.probe (out P f ∘ D.raw) k

theorem fourProduct (f : Field V α) (x : Color) (u v : V) :
    traverse (four f x u v) 4 = (tr f x b u)⁻¹ * tr f x b v := by
  simp [DiskGeometry.traverse,four,tr,mul_assoc]

theorem joinEight (p q : ℕ → Perm α) :
    traverse (join4 p q) 8 = traverse p 4 * traverse q 4 := by
  simp [DiskGeometry.traverse,join4,mul_assoc]

theorem joinTwelve (p q : ℕ → Perm α) :
    traverse (join4 p q) 12 = traverse p 4 * traverse q 8 := by
  simp [DiskGeometry.traverse,join4,mul_assoc]

theorem readBorder (f : Field V α) (t : Test B) :
    traverse (border f t) (size t) = value f t := by
  cases t with
  | comparison r other =>
    simp only [size,border,value,joinEight,Xrow,B.code r]
    cases z : B.pos r <;>
      simp [fourProduct,observed,dest,base,tr,Assembly.read,mul_assoc]
  | restart i hi => simp [size,border,value,fourProduct,out]
  | checkpoint k hk hk' =>
    simp [size,border,value,joinTwelve,joinEight,fourProduct,Tagged.probe,Tagged.ratio,out,mul_assoc]

theorem readCorrect (f : Field V α) (r : R) (B : Anchors D) :
    observed P (corrected D f) r = Yrow D f r := by
  unfold observed dest base corrected
  rw [reBC _ _ _ _ _ (B.endMask r).1,reBC _ _ _ _ _ (B.startMask r).1]
  simp [B.atEnd,B.atStart,BC]

theorem outCorrect (f : Field V α) (i : S) (B : Anchors D) :
    out P (corrected D f) i = Zslot D f i := by
  unfold out corrected
  rw [reAB _ _ _ _ _ (P.src3 i b),B.atSource]

theorem closes (f : Field V α) (t : Test B) :
    traverse (border (corrected D f) t) (size t) = 1 := by
  rw [readBorder]
  cases t with
  | comparison r other =>
    simp only [value,readCorrect f r B,Xrow,Yrow,B.code r]
    have z : read D (corrected D f) (B.name r) = correct j (read D f) (B.name r) := by
      unfold Assembly.read
      rw [readCorrect _ _ B,Yrow,B.first,FreeGroup.lift_apply_of]
      rfl
    cases h : B.pos r <;> simp [z]
  | restart i hi =>
    rw [value,outCorrect _ _ B,outCorrect _ _ B]
    simp [Zslot,D.restart _ hi,(D.origin i).1,(D.origin i).2]
  | checkpoint k hk hk' =>
    have e (i) (hi : i ≤ 10*n+9) : out P (corrected D f) (D.raw i) = out P f (D.raw 0) := by
      rw [outCorrect _ _ B]; simp [Zslot,(D.killed i hi).1,(D.killed i hi).2]
    simp only [value,Tagged.probe,Tagged.ratio,Function.comp_apply]
    rw [e 7 (by omega),e (7+10*k) (by omega),e 5 (by omega),e (5+10*k) (by omega),
      e 3 (by omega),e (3+10*k) (by omega)]
    simp


variable [Fintype α] [Nonempty α] [DecidableEq α] {f g : Field V α} {e : ℝ}

def AllNear (p q : ℕ → Perm α) (e : ℝ) := ∀ i, hamming (p i) (q i) ≤ e

omit [Nonempty α] in
theorem fourNear (cl : Close P.toShape f g e) {x : Color} {u v : V}
    (hu : PairAt P.toShape b x u) (hv : PairAt P.toShape b x v) :
    AllNear (four f x u v) (four g x u v) e := by
  rintro (_|_|_|i)
  · exact cl.1 _ _ hu.1
  · simp only [four,inverseDistance]; exact cl.1 _ _ hu.2
  · exact cl.1 _ _ hv.2
  · simp only [four,inverseDistance]; exact cl.1 _ _ hv.1

omit [Nonempty α] in
theorem joinNear {p q p' q' : ℕ → Perm α}
    (s : AllNear p p' e) (t : AllNear q q' e) : AllNear (join4 p q) (join4 p' q') e := by
  intro i
  unfold join4
  split
  · exact s _
  · exact t _

omit [Nonempty α] in
theorem borderNear (cl : Close P.toShape f g e) (t : Test B) :
    AllNear (border f t) (border g t) e := by
  have ab (i) : PairAt P.toShape b a (P.src i) := ⟨P.src3 i b,P.src3 i a⟩
  cases t with
  | comparison r _ =>
    simp only [border]
    refine joinNear (fourNear cl (B.endMask r) (B.startMask r)) ?_
    split
    · exact fourNear cl (B.startMask _) (B.endMask _)
    · exact fourNear cl (B.endMask _) (B.startMask _)
  | restart i _ => exact fourNear cl (ab _) (ab _)
  | checkpoint k _ _ =>
    exact joinNear (fourNear cl (ab _) (ab _))
      (joinNear (fourNear cl (ab _) (ab _)) (fourNear cl (ab _) (ab _)))

structure Triangles (f : Field V α) (m : Test B → ℕ → ℕ → Perm α) (η : ℝ) : Prop where
  old : Faces P.toShape f η
  reverse : ∀ t i k, m t i k = (m t k i)⁻¹
  attach : ∀ t i, i < size t → boundary (m t) (size t) i = border f t i
  ring : ∀ t u v, u < size t → v = (u+1)%size t → Sector (m t) (size t) η u v
  core : ∀ t u v w, u < v → v < w → w < size t → Ear (size t) u v w →
    Face (m t) η (2*size t+u) (2*size t+v) (2*size t+w)

variable {m : Test B → ℕ → ℕ → Perm α}

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem sameRead {p q : ℕ → Perm α} {k : ℕ} (eq : ∀ i, i < k → p i = q i) :
    DiskGeometry.traverse p k = DiskGeometry.traverse q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DiskGeometry.traverse,DiskGeometry.traverse,ih (fun i h => eq i (by omega)),eq k (by omega)]

theorem lengths (t : Test B) : 4 ≤ size t ∧ size t ≤ 12 := by
  cases t <;> simp [size]

theorem diskChecks (he : 0 ≤ η) (tri : Triangles f m η) : Checks D f (58*η) := by
  have sm (t : Test B) : move (value f t) ≤ 58*η := by
    have z := boundaryEstimate (lengths t).1 (lengths t).2 he (tri.reverse t) (tri.ring t) (tri.core t)
    rwa [sameRead (tri.attach t),readBorder] at z
  constructor
  · intro v w a x hv hw
    exact (tri.old v w a x hv hw).trans (by linarith)
  · intro r
    by_cases hr : r = D.rep (B.name r)
    · have q : Xrow D f r = observed P f r := by
        rw [Xrow,B.code r,if_pos (B.sign r hr),FreeGroup.lift_apply_of,Assembly.read,← hr]
      rw [q,mul_inv_cancel,move,hamming_self]; positivity
    · exact sm (.comparison r hr)
  · exact fun k hk hk' => sm (.checkpoint k hk hk')
  · exact fun i hi => sm (.restart i hi)

/-- A single repaired old assignment and simultaneous disk extensions.
    Boundary conditions compare actual directed spokes. The output agrees
    on repeated visits even if vertex potentials on the disk do not. -/
theorem uniformTriangles (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (hl : 19 ≤ L) (he : 0 ≤ η) (tri : Triangles f m η) :
    ∃ (g : Field V α) (M : Test B → ℕ → ℕ → Perm α),
      Flat P.toShape g ∧ Close P.toShape f g (58*(1+11*guarantee L δ)*η) ∧
      (∀ t i k, M t i k = (M t k i)⁻¹) ∧
      (∀ t i k l, M t i k * M t k l = M t i l) ∧
      (∀ t i, i < size t → boundary (M t) (size t) i = border g t i) ∧
      (∀ t i k, DiskEdge (size t) i k →
        hamming (m t i k) (M t i k) ≤ 58*(1+11*guarantee L δ)*η) := by
  have cost : 0 ≤ guarantee L δ := by
    have q := ratePositive hd hd'
    unfold guarantee factorCost
    positivity
  have res := uniformRepair D obs hd hd' hl (by positivity) (diskChecks he tri)
  have ext (t : Test B) := glueEstimate (lengths t).1 (lengths t).2 he
    (tri.reverse t) (tri.ring t) (tri.core t) cost
    (fun _ => ⟨closes f t, fun i hi => by rw [tri.attach t i hi]; exact borderNear res.2 t i⟩)
  choose M rev eq agree paid using ext
  refine ⟨_,M,res.1,?_,rev,eq,agree,paid⟩
  have cmp : guarantee L δ * (58*η) ≤ 58*(1+11*guarantee L δ)*η := by
    nlinarith [mul_nonneg cost he]
  exact ⟨fun x v h => (res.2.1 x v h).trans cmp,fun v w h => (res.2.2 v w h).trans cmp⟩

end
end Switch.Gluing
