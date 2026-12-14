import Lipschitz

/-! The two possible prefix centers are the identity and one signed
representative. This controls even nonconsecutive chords on the disk. -/
namespace Switch.DiskLip
open Switch.Incidence Switch.Incidence.Color Switch.Assembly Switch.Gluing
open Switch.Repair Switch.Amplify Switch.Contractible Switch.DiskGeometry Equiv
noncomputable section
variable {V S R α ι κ J : Type} {P : Layout V S R} {K : Set (FreeGroup κ)}
    {j : Bool} {L n : ℕ} {D : Plan P K j ι J L n} {B : Anchors D}
local notation "prod" => DiskGeometry.traverse
variable [Fintype α] [Nonempty α] [DecidableEq α] {e : ℝ}
    {f g : Field V α} {y z : Perm α}

def Zone (y z p q : Perm α) (e : ℝ) :=
  hamming p q ≤ 2*e ∨ hamming (y⁻¹*p) (z⁻¹*q) ≤ 2*e

omit [Nonempty α] in
theorem center {p q : Perm α} (h : hamming p q ≤ 2*e) : Zone y z (y*p) (z*q) e :=
  Or.inr (by simpa using h)

theorem zoneBound {a b c d : Perm α} (he : 0 ≤ e) (hy : hamming y z ≤ 4*e)
    (x : Zone y z a c e) (w : Zone y z b d e) :
    hamming (a⁻¹*b) (c⁻¹*d) ≤ 8*e := by
  have up (u v : Perm α) (t : hamming (y⁻¹*u) (z⁻¹*v) ≤ 2*e) : hamming u v ≤ 6*e := by
    have l := productDistance y (y⁻¹*u) z (z⁻¹*v)
    rw [mul_inv_cancel_left,mul_inv_cancel_left] at l
    linarith
  rcases x with h|h <;> rcases w with k|k
  · linarith [ratioDistance a b c d]
  · linarith [ratioDistance a b c d,up b d k]
  · linarith [ratioDistance a b c d,up a c h]
  · have t := ratioDistance (y⁻¹*a) (y⁻¹*b) (z⁻¹*c) (z⁻¹*d)
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at t
    linarith

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem splitProd (p q : ℕ → Perm α) (k : ℕ) :
    prod (join4 p q) (4+k) = prod p 4 * prod q k := by
  induction k with
  | zero => simp [DiskGeometry.traverse,join4]
  | succ k ih =>
    rw [← Nat.add_assoc,DiskGeometry.traverse,ih,DiskGeometry.traverse,mul_assoc]
    simp [DiskGeometry.traverse,join4,show ¬4+k<4 by omega]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem front (p q : ℕ → Perm α) {i} (hi : i < 4) :
    prod (join4 p q) i = prod p i :=
  sameRead (fun k hk => if_pos (show k < 4 by omega))

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem three (h : Field V α) (x : Color) (u v : V) :
    prod (four h x u v) 3 = prod (four h x u v) 4 * h.sp b v := by
  simp [DiskGeometry.traverse,four,mul_assoc]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem backTwo (h : Field V α) (x : Color) (u v : V) :
    prod (four h x u v) 2 = prod (four h x u v) 4 * tr h b x v := by
  simp [DiskGeometry.traverse,four,tr,mul_assoc]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem frontTwo (h : Field V α) (x : Color) (u v : V) :
    prod (four h x u v) 2 = tr h b x u := by
  simp [DiskGeometry.traverse,four,tr]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem fromEnds (h : Field V α) (x : Color) (u v : V) :
    prod (four h x u v) 4 = tr h b x u * (tr h b x v)⁻¹ := by
  simp [DiskGeometry.traverse,four,tr,mul_assoc]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem startBC (B : Anchors D) (h : Field V α) (r : R) :
    tr (corrected D h) b c (P.ps r) = base P h r := by
  rw [corrected,reBC _ _ _ _ _ (B.startMask r).1,B.atStart]; rfl

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem endBC (B : Anchors D) (h : Field V α) (r : R) :
    tr (corrected D h) b c (P.pt r) = Yrow D h r * base P h r := by
  rw [corrected,reBC _ _ _ _ _ (B.endMask r).1,B.atEnd]; rfl

theorem baseCost (B : Anchors D) (cl : Close P.toShape f g e) (r : R) :
    hamming (base P f r) (base P g r) ≤ 2*e := by
  unfold base tr
  apply (productDistance _ _ _ _).trans
  rw [inverseDistance,two_mul]
  exact add_le_add (cl.1 _ _ (B.startMask r).1) (cl.1 _ _ (B.startMask r).2)

theorem abCost (cl : Close P.toShape f g e) (i : S) :
    hamming (out P f i) (out P g i) ≤ 2*e := by
  unfold out tr
  apply (productDistance _ _ _ _).trans
  rw [inverseDistance,two_mul]
  exact add_le_add (cl.1 _ _ (P.src3 i a)) (cl.1 _ _ (P.src3 i b))

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem leaf (D : Plan P K j ι J L n) (h : Field V α) (u : V) :
    (corrected D h).sp b u = h.sp b u := rfl

theorem firstHalf (B : Anchors D) (r : R) (he : 0 ≤ e) (cl : Close P.toShape f g e)
    {i : ℕ} (hi : i < 4) :
    Zone (Yrow D f r) (Yrow D g r)
      (prod (four (corrected D f) c (P.pt r) (P.ps r)) i)
      (prod (four (corrected D g) c (P.pt r) (P.ps r)) i) e := by
  interval_cases i
  · left; simp [DiskGeometry.traverse,hamming_self,he]
  · left; simp only [DiskGeometry.traverse,four,one_mul,leaf]
    linarith [cl.1 _ _ (B.endMask r).1]
  · rw [frontTwo,frontTwo,endBC B,endBC B]; exact center (baseCost B cl _)
  · rw [three,three,fromEnds,fromEnds,endBC B,endBC B,startBC B,startBC B,
        mul_inv_cancel_right,mul_inv_cancel_right,leaf,leaf]
    exact center (by linarith [cl.1 _ _ (B.startMask r).1])


omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem headProd (B : Anchors D) (r : R) (h : Field V α) :
    prod (four (corrected D h) c (P.pt r) (P.ps r)) 4 = Yrow D h r := by
  rw [fromEnds,endBC B,startBC B,mul_inv_cancel_right]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem lastStep (h : Field V α) (u v : V) (l : Perm α)
    (cl : l * prod (four h c u v) 4 = 1) :
    l * prod (four h c u v) 3 = h.sp b v := by
  rw [three,← mul_assoc,cl,one_mul]

theorem secondHalf (B : Anchors D) (r : R) (hr : r ≠ D.rep (B.name r))
    (he : 0 ≤ e) (cl : Close P.toShape f g e)
    {i : ℕ} (hi : i < 4) :
    Zone (Yrow D f r) (Yrow D g r)
      (prod (border (corrected D f) (.comparison (B:=B) r hr)) (4+i))
      (prod (border (corrected D g) (.comparison (B:=B) r hr)) (4+i)) e := by
  have endp (h : Field V α) := closes h (.comparison (B:=B) r hr)
  simp only [border,splitProd,headProd B]
  simp only [size,border,joinEight,headProd B] at endp
  interval_cases i
  · right; simp [DiskGeometry.traverse,hamming_self,he]
  · cases p : B.pos r <;> apply center
    · simp only [Bool.false_eq_true,if_false,DiskGeometry.traverse,four,one_mul,leaf]
      linarith [cl.1 _ _ (B.endMask (D.rep (B.name r))).1]
    · simp only [if_true,DiskGeometry.traverse,four,one_mul,leaf]
      linarith [cl.1 _ _ (B.startMask (D.rep (B.name r))).1]
  · cases p : B.pos r
    · have ca (h : Field V α) : Yrow D h r = (Yrow D h (D.rep (B.name r)))⁻¹ := by
        simp [Yrow,B.code r,p,B.first r]
      left
      simp only [Bool.false_eq_true,if_false,frontTwo,endBC B,ca,inv_mul_cancel_left]
      exact baseCost B cl _
    · simp only [if_true,frontTwo,startBC B]
      exact center (baseCost B cl _)
  · cases p : B.pos r <;> left <;> simp only [p,Bool.false_eq_true,if_false,if_true] at endp ⊢
    · rw [lastStep _ _ _ _ (endp f),lastStep _ _ _ _ (endp g),leaf,leaf]
      linarith [cl.1 _ _ (B.startMask (D.rep (B.name r))).1]
    · rw [lastStep _ _ _ _ (endp f),lastStep _ _ _ _ (endp g),leaf,leaf]
      linarith [cl.1 _ _ (B.endMask (D.rep (B.name r))).1]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem abRead (B : Anchors D) (h : Field V α) (u : S) :
    tr (corrected D h) b a (P.src u) = (Zslot D h u)⁻¹ := by
  rw [← outCorrect _ _ B]; simp [out,tr]

def Narrow (p q : ℕ → Perm α) (n : ℕ) (e : ℝ) :=
  ∀ i, i < n → hamming (prod p i) (prod q i) ≤ 2*e

theorem pairNarrow (B : Anchors D) (u v w : S)
    (hu : ∀ h : Field V α, Zslot D h u = out P h w)
    (hv : ∀ h : Field V α, Zslot D h v = out P h w)
    (he : 0 ≤ e) (cl : Close P.toShape f g e) :
    Narrow (four (corrected D f) a (P.src u) (P.src v))
      (four (corrected D g) a (P.src u) (P.src v)) 4 e := by
  intro i hi
  interval_cases i
  · simp [DiskGeometry.traverse,hamming_self,he]
  · simp only [DiskGeometry.traverse,four,one_mul,leaf]
    linarith [cl.1 _ _ (P.src3 u b)]
  · rw [frontTwo,frontTwo,abRead B,abRead B,hu,hu,inverseDistance]
    exact abCost cl w
  · rw [three,three,fromEnds,fromEnds,abRead B,abRead B,abRead B,abRead B,
        hu,hu,hv,hv,mul_inv_cancel,mul_inv_cancel,one_mul,one_mul,leaf,leaf]
    linarith [cl.1 _ _ (P.src3 v b)]

omit [Nonempty α] in
theorem joinNarrow {p q u v : ℕ → Perm α} (sm : Narrow p q 4 e)
    (lp : prod p 4 = 1) (lq : prod q 4 = 1) (st : Narrow u v n e) :
    Narrow (join4 p u) (join4 q v) (4+n) e := by
  intro i hi
  by_cases h : i < 4
  · rw [front _ _ h,front _ _ h]; exact sm i h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [splitProd,splitProd,lp,lq,one_mul,one_mul]
    exact st r (by omega)


def path (B : Anchors D) (h : Field V α) (t : Test B) := border (corrected D h) t

theorem positions (he : 0 ≤ e) (cl : Close P.toShape f g e) (t : Test B) :
    ∃ y z : Perm α, hamming y z ≤ 4*e ∧ ∀ i, i < size t →
      Zone y z (prod (path B f t) i) (prod (path B g t) i) e := by
  cases t with
  | comparison r hr =>
    refine ⟨_,_,Lipschitz.YrowClose B he cl r,fun i hi => ?_⟩
    change i < 8 at hi
    by_cases h : i < 4
    · simp only [path,border,front _ _ h]; exact firstHalf B r he cl h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      exact secondHalf B r hr he cl (by omega)
  | restart i hi =>
    refine ⟨1,1,by rw [hamming_self]; positivity,fun k hk => Or.inl ?_⟩
    exact pairNarrow B (D.root i) i (D.root i)
      (by intro h; simp [Zslot,(D.origin i).1,(D.origin i).2])
      (by intro h; simp [Zslot,D.restart _ hi]) he cl k hk
  | checkpoint k hk hn =>
    let q := fun (h : Field V α) (u v : ℕ) =>
      four (corrected D h) a (P.src (D.raw u)) (P.src (D.raw v))
    have atRaw (u : ℕ) (hu : u ≤ 10*n+9) (h : Field V α) :
        Zslot D h (D.raw u) = out P h (D.raw 0) := by
      simp [Zslot,(D.killed u hu).1,(D.killed u hu).2]
    have small (u v) (hu : u ≤ 10*n+9) (hv : v ≤ 10*n+9) :
        Narrow (q f u v) (q g u v) 4 e :=
      pairNarrow B _ _ _ (atRaw u hu) (atRaw v hv) he cl
    have endp (h : Field V α) (u v) (hu : u ≤ 10*n+9) (hv : v ≤ 10*n+9) :
        prod (q h u v) 4 = 1 := by
      unfold q
      rw [fromEnds,abRead B,abRead B,atRaw _ hu,atRaw _ hv,mul_inv_cancel]
    have one := small (7+10*k) 7 (by omega) (by omega)
    have two := small 5 (5+10*k) (by omega) (by omega)
    have three' := small 3 (3+10*k) (by omega) (by omega)
    have w := joinNarrow one (endp _ _ _ (by omega) (by omega)) (endp _ _ _ (by omega) (by omega))
      (joinNarrow two (endp _ _ _ (by omega) (by omega)) (endp _ _ _ (by omega) (by omega)) three')
    exact ⟨1,1,by rw [hamming_self]; positivity,fun i hi => Or.inl (w i hi)⟩

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem bounds {u v : ℕ} (a : DiskEdge n u v) : u < 3*n ∧ v < 3*n := by
  have q (i k : ℕ) (h : Forward n i k) : i < 3*n ∧ k < 3*n := by
    rcases h with ⟨r,hr,b⟩|⟨r,s,hr,rfl,b⟩|⟨r,s,z,hz,_,b⟩
    · simp only [Prod.mk.injEq] at b; omega
    · have t := Nat.mod_lt (r+1) (show 0<n by omega)
      simp only [Prod.mk.injEq] at b; omega
    · simp only [Prod.mk.injEq] at b; omega
  exact a.elim (q _ _) (fun h => (q _ _ h).symm)

def panel (B : Anchors D) (h : Field V α) (t : Test B) (m : ℕ → ℕ → Perm α) :=
  flat (potential m (path B h t) (size t))

theorem radialFactors {m l : ℕ → ℕ → Perm α} (he : 0 ≤ e)
    (cl : ∀ i k, DiskEdge n i k → hamming (m i k) (l i k) ≤ e)
    (a b : ℕ → Perm α) (i : ℕ) (hi : i < 3*n) :
    ∃ u x y, u < n ∧ hamming x y ≤ 2*e ∧
      potential m a n i = prod a u * x ∧ potential l b n i = prod b u * y := by
  by_cases s : i < n
  · exact ⟨i,1,1,s,by rw [hamming_self]; positivity,by simp [potential,s],by simp [potential,s]⟩
  by_cases k : i < 2*n
  · have r : i-n < n := by omega
    have ac : DiskEdge n (i-n) i := Or.inl (Or.inl ⟨i-n,r,Or.inl (by simp; omega)⟩)
    exact ⟨i-n,m (i-n) i,l (i-n) i,r,(cl _ _ ac).trans (by linarith),
      by simp [potential,s,k],by simp [potential,s,k]⟩
  · have r : i-2*n < n := by omega
    have ac : DiskEdge n (i-2*n) (i-n) := Or.inl (Or.inl ⟨i-2*n,r,Or.inl (by simp; omega)⟩)
    have bd : DiskEdge n (i-n) i := Or.inl (Or.inl ⟨i-2*n,r,Or.inr (by simp; omega)⟩)
    refine ⟨i-2*n,m (i-2*n) (i-n)*m (i-n) i,l (i-2*n) (i-n)*l (i-n) i,r,
      (productDistance _ _ _ _).trans ((add_le_add (cl _ _ ac) (cl _ _ bd)).trans (by linarith)),?_,?_⟩
    all_goals simp [potential,s,k,mul_assoc]

theorem panelClose (he : 0 ≤ e) (cl : Close P.toShape f g e)
    (t : Test B) {m l : ℕ → ℕ → Perm α}
    (near : ∀ i k, DiskEdge (size t) i k → hamming (m i k) (l i k) ≤ e)
    (i k) (ad : DiskEdge (size t) i k) :
    hamming (panel B f t m i k) (panel B g t l i k) ≤ 12*e := by
  obtain ⟨y,z,hy,loc⟩ := positions he cl t
  obtain ⟨u,a,b,hu,h1,s1,s2⟩ := radialFactors he near (path B f t) (path B g t) i (bounds ad).1
  obtain ⟨v,c,d,hv,h2,s3,s4⟩ := radialFactors he near (path B f t) (path B g t) k (bounds ad).2
  have res := zoneBound he hy (loc u hu) (loc v hv)
  simp only [panel,flat,s1,s2,s3,s4,mul_inv_rev,mul_assoc]
  apply (productDistance _ _ _ _).trans
  rw [inverseDistance]
  rw [← mul_assoc,← mul_assoc]
  exact (add_le_add h1 ((productDistance _ _ _ _).trans (add_le_add res h2))).trans
    (by linarith)

end
end Switch.DiskLip
