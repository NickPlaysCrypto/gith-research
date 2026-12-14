import Contractible
import Mathlib.Data.Sym.Sym2
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases

/-!
Two-ring disks in the tree gauge. The outer, collar and inner vertices are
numbered i, n+i, 2*n+i. Boundary visits remain separate even when their
images coincide. No commutativity or small-error hypotheses are needed.
-/
namespace Switch.DiskGeometry
open Equiv Switch.Amplify Switch.Contractible

/-- Upper triangular part of the alternating ear graph, including its perimeter. -/
def Chord (n i j : ℕ) : Prop := j = i+1 ∨ i+j+1 = n ∨ i+j = n

/-- Ears with the middle vertex in increasing cyclic order after cutting at zero. -/
def Ear (n i k j : ℕ) : Prop :=
  (i+j+1 = n ∧ k = i+1) ∨ (i+j = n ∧ k+1 = j)

theorem innerFlag {n i k j : ℕ} (a : i < k) (b : k < j)
    (u : Chord n i k) (v : Chord n k j) (w : Chord n i j) :
    Ear n i k j := by
  unfold Chord at *
  unfold Ear
  omega

theorem innerFaces {n i k j : ℕ} (a : i < k) (b : k < j) (h : Ear n i k j) :
    Chord n i k ∧ Chord n k j ∧ Chord n i j := by
  unfold Ear at h
  unfold Chord
  omega

theorem innerNoFour {n i j k l : ℕ} (a : i < j) (b : j < k) (c : k < l)
    (s : Chord n i k) (t : Chord n i l) (u : Chord n j l) : False := by
  unfold Chord at *
  omega

/-- The two collars over consecutive edges have precisely one common old
    neighbor, allowing arbitrary repetitions outside these three visits. -/
theorem adjacentCollars {V : Type*} {x y z a : V} (spur : x ≠ z)
    (left : a = x ∨ a = y) (right : a = y ∨ a = z) : a = y := by
  rcases left with hx | hy
  · exact right.resolve_right (fun hz => spur (hx.symm.trans hz))
  · exact hy

theorem collarNoFour {V : Type*} {x y z a b : V} (spur : x ≠ z) (ab : a ≠ b)
    (h₁ : a = x ∨ a = y) (h₂ : a = y ∨ a = z)
    (h₃ : b = x ∨ b = y) (h₄ : b = y ∨ b = z) : False :=
  ab ((adjacentCollars spur h₁ h₂).trans (adjacentCollars spur h₃ h₄).symm)

section
variable {α : Type} [Fintype α] [DecidableEq α]

def Face (f : ℕ → ℕ → Perm α) (η : ℝ) (i j k : ℕ) : Prop :=
  hamming (f i j * f j k) (f i k) ≤ η

/-- Explicit triangle inequalities for the four triangles of one sector. -/
def Sector (f : ℕ → ℕ → Perm α) (n : ℕ) (η : ℝ) (i j : ℕ) : Prop :=
    Face f η i j (n+i) ∧ Face f η j (n+i) (n+j) ∧
    Face f η (n+i) (n+j) (2*n+i) ∧ Face f η (n+j) (2*n+i) (2*n+j)

/-- The radial edges of the gauge tree. -/
def Radial (f : ℕ → ℕ → Perm α) (n i : ℕ) : Prop :=
  f i (n+i) = 1 ∧ f (n+i) (2*n+i) = 1

/-- All five nonradial edges of a sector. -/
def Costs (f : ℕ → ℕ → Perm α) (n i j : ℕ) (t : ℝ) : Prop :=
    move (f i j) ≤ t ∧ move (f j (n+i)) ≤ t ∧
    move (f (n+i) (n+j)) ≤ t ∧ move (f (n+j) (2*n+i)) ≤ t ∧
    move (f (2*n+i) (2*n+j)) ≤ t

variable [Nonempty α]
variable {n i j : ℕ} {η e : ℝ} {f : ℕ → ℕ → Perm α}

omit [Nonempty α] in
theorem moveFlip (g : Perm α) : move g⁻¹ = move g := by
  simpa [move] using inverseDistance g 1

theorem nearInverse {x y : Perm α} (h : hamming (x*y) 1 ≤ η) :
    move x ≤ move y + η ∧ move y ≤ move x + η := by
  have a := hamming_tri x y⁻¹ 1
  have b := hamming_tri y x⁻¹ 1
  have c : hamming x y⁻¹ = hamming (x*y) 1 := by
    rw [← hamming_right y x y⁻¹, inv_mul_cancel]
  have d : hamming y x⁻¹ = hamming (x*y) 1 := by
    rw [← hamming_left x y x⁻¹, mul_inv_cancel]
  change move x ≤ hamming x y⁻¹ + move y⁻¹ at a
  change move y ≤ hamming y x⁻¹ + move x⁻¹ at b
  rw [c,moveFlip] at a
  rw [d,moveFlip] at b
  constructor <;> linarith

theorem sectorBounds (ri : Radial f n i) (rj : Radial f n j) (s : Sector f n η i j)
    (h : move (f i j) ≤ e ∨ move (f (2*n+i) (2*n+j)) ≤ e) (hn : 0 ≤ η) :
    Costs f n i j (e+4*η) := by
  obtain ⟨a,b,c,d⟩ := s
  unfold Face at a b c d
  rw [ri.1] at a
  rw [rj.1] at b
  rw [ri.2] at c
  rw [rj.2] at d
  obtain ⟨a₁,a₂⟩ := nearInverse a
  obtain ⟨b₁,b₂⟩ := nearInverse b
  obtain ⟨c₁,c₂⟩ := nearInverse c
  obtain ⟨d₁,d₂⟩ := nearInverse d
  unfold Costs
  rcases h with h|h <;> refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hn,h,a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂]

theorem chordStep {x y z : Perm α} (h : hamming (x*y) z ≤ η) :
    move z ≤ move x + move y + η := by
  have p := productDistance x y 1 1
  rw [one_mul] at p
  have q := hamming_tri z (x*y) 1
  rw [hamming_symm z (x*y)] at q
  unfold move
  linarith only [h,p,q]

theorem chordBound {i j : ℕ} (sides : ∀ a, a+1 < n →
      move (f (2*n+a) (2*n+(a+1))) ≤ e+4*η)
    (faces : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c))
    (hij : i < j) (hj : j < n) (h : Chord n i j) :
    move (f (2*n+i) (2*n+j)) ≤ ((j : ℝ)-i)*(e+5*η)-η := by
  by_cases small : j = i+1
  · subst j
    rw [Nat.cast_succ]
    linarith only [sides i hj]
  rcases h with h|h|h
  · contradiction
  · have l := sides i (by omega)
    have r := chordBound (i:=i+1) (j:=j) sides faces (by omega) hj
      (Or.inr (Or.inr (by omega)))
    have p := chordStep (faces i (i+1) j (by omega) (by omega) hj (Or.inl ⟨h,rfl⟩))
    rw [Nat.cast_succ] at r
    linarith only [l,r,p]
  · have l := chordBound (i:=i) (j:=j-1) sides faces (by omega) (by omega)
      (Or.inr (Or.inl (by omega)))
    have r := sides (j-1) (by omega)
    have p := chordStep (faces i (j-1) j (by omega) (by omega) hj
      (Or.inr ⟨h,by omega⟩))
    rw [show j-1+1 = j by omega] at r
    rw [Nat.cast_sub (by omega),Nat.cast_one] at l
    linarith only [l,r,p]
termination_by j-i
decreasing_by all_goals omega


/-- Face tests in the gauged coordinates and a radial tree with controlled
    changes on the first n-1 boundary edges bound every remaining edge. -/
theorem diskBound (hn : 4 ≤ n) (hn' : n ≤ 12) (he : 0 ≤ e) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rad : ∀ a, a < n → Radial f n a)
    (outer : ∀ a, a+1 < n → move (f a (a+1)) ≤ e)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c)) :
    (∀ a b, a < n → b = (a+1)%n → Costs f n a b (11*e+58*η)) ∧
    (∀ a b, a < b → b < n → Chord n a b →
      move (f (2*n+a) (2*n+b)) ≤ 11*e+54*η) := by
  have strip : ∀ a, a+1 < n → Costs f n a (a+1) (e+4*η) := by
    intro a ha
    exact sectorBounds (rad _ (by omega)) (rad _ ha)
      (rings a _ (by omega) (Nat.mod_eq_of_lt ha).symm)
      (Or.inl (outer a ha)) hη
  have poly : ∀ a b, a < b → b < n → Chord n a b →
      move (f (2*n+a) (2*n+b)) ≤ 11*e+54*η := by
    intro a b hab hb chord
    have r := chordBound (fun i hi => (strip i hi).2.2.2.2) ears hab hb chord
    have h : (b : ℝ) ≤ 11 := by exact_mod_cast (show b ≤ 11 by omega)
    have q := mul_le_mul_of_nonneg_right
      (show (b : ℝ)-a ≤ 11 by linarith [Nat.cast_nonneg (α:=ℝ) a])
      (show 0 ≤ e+5*η by linarith)
    linarith only [q,r]
  refine ⟨?_,poly⟩
  intro a b ha hb
  by_cases h : a+1 < n
  · rw [hb,Nat.mod_eq_of_lt h]
    obtain ⟨r,s,t,u,v⟩ := strip a h
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have ha' : a+1 = n := by omega
    have hb' : b = 0 := by rw [hb,ha',Nat.mod_self]
    have r := poly b a (by omega) ha (Or.inr (Or.inl (by omega)))
    rw [rev (2*n+b) (2*n+a),moveFlip] at r
    have p := sectorBounds (rad a ha) (rad b (by omega)) (rings a b ha hb)
      (Or.inr r) hη
    rwa [show 11*e+54*η+4*η = 11*e+58*η by ring] at p

/-- With the old boundary tree retained, the seam edge is the holonomy
    in this gauge. Repeated boundary visits have not been identified. -/
theorem seamBound (hn : 4 ≤ n) (hn' : n ≤ 12) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rad : ∀ a, a < n → Radial f n a)
    (outer : ∀ a, a+1 < n → f a (a+1) = 1)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c)) :
    move (f (n-1) 0) ≤ 58*η := by
  have h := diskBound hn hn' (le_refl (0:ℝ)) hη rev rad
    (fun a h => by rw [outer a h,move,hamming_self]) rings ears
  have s := h.1 (n-1) 0 (by omega) (by rw [show n-1+1=n by omega,Nat.mod_self])
  simpa using s.1



/-! The exact Euclidean extension. All coordinates in this section are
    multiplied by three, so that they are natural numbers. -/

variable {I K V : Type} [Fintype I] [Fintype K]

def dot (x y : K → ℕ) : ℕ := ∑ a, x a*y a

theorem dotFlip (x y : K → ℕ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dotAppend {L : Type} [Fintype L] (x y : K → ℕ) (u v : L → ℕ) :
    dot (Sum.elim x u) (Sum.elim y v) = dot x y + dot u v := by
  simp [dot,Fintype.sum_sum_type]

theorem squareColumn (w : ℕ) : ∃ t : Fin 4 → ℕ, dot t t = w := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares w
  refine ⟨![a,b,c,d],?_⟩
  simpa [dot,Fin.sum_univ_four,pow_two] using h

/-- One common compression works for arbitrary labels, including both copies
    of each point and arbitrary column amplitudes. -/
theorem compress (w : I → ℕ) :
    ∃ T : (I → ℕ) → I × Fin 4 → ℕ, T 0 = 0 ∧
    ∀ x y, dot (T x) (T y) = ∑ i, w i*x i*y i := by
  choose t ht using fun i => squareColumn (w i)
  refine ⟨fun x p => t p.1 p.2*x p.1,by funext p; simp,?_⟩
  intro x y
  unfold dot
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ht i,dot,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq V]

/-- Edge width after the old palette and owner overlaps have been counted. -/
def width (p : V → K → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => 9*228 - dot (p x) (p y),by
    intro x y
    dsimp only
    rw [dotFlip]⟩

def incidence (E : Finset (Sym2 V)) (x : V) (a : E) : ℕ :=
  if x ∈ a.val then 1 else 0

def spent (p : V → K → ℕ) (E : Finset (Sym2 V)) (x : V) : ℕ :=
  ∑ a : E, width p a.val * incidence E x a * incidence E x a

theorem spentBound (p : V → K → ℕ) (E : Finset (Sym2 V)) (x : V)
    (hd : (Finset.univ.filter fun a : E => x ∈ a.val).card ≤ 6) :
    spent p E x ≤ 6*(9*228) := by
  have h : ∀ a : Sym2 V, width p a ≤ 9*228 := by
    apply Sym2.ind
    intro i j
    exact Nat.sub_le _ _
  have r : spent p E x = ∑ a : E with x ∈ a.val, width p a.val := by
    rw [Finset.sum_filter,spent]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : x ∈ a.val <;> simp [incidence,ha]
  rw [r]
  exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => h a.val).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hd)

/-- Two distinct vertices share precisely the column for their unordered pair,
    provided that pair was requested. -/
theorem commonBlock (p : V → K → ℕ) (E : Finset (Sym2 V)) {x y : V} (h : x ≠ y) :
    (∑ a : E, width p a.val * incidence E x a * incidence E y a) =
      if s(x,y) ∈ E then 9*228 - dot (p x) (p y) else 0 := by
  have vanish : ∀ a : E, a.val ≠ s(x,y) →
      width p a.val * incidence E x a * incidence E y a = 0 := by
    intro a ha
    by_cases hx : x ∈ a.val
    · have hy : y ∉ a.val := fun hy => ha (Sym2.eq_of_ne_mem h hx hy
        (Sym2.mem_mk_left x y) (Sym2.mem_mk_right x y))
      simp [incidence,hy]
    · simp [incidence,hx]
  by_cases hx : s(x,y) ∈ E
  · rw [if_pos hx,Finset.sum_eq_single (⟨s(x,y),hx⟩ : E)]
    · simp [incidence,width,Sym2.mem_iff]
    · exact fun a _ ha => vanish a (fun e => ha (Subtype.ext e))
    · simp
  · rw [if_neg hx]
    exact Finset.sum_eq_zero fun a _ => vanish a
      (fun e => hx (e ▸ a.property))

variable [Fintype V]

/-- Add packed rational edge and private blocks for a graph of maximum degree
    six. This is an existence proof in dimension |K| + 4|E| + 4|V|. -/
theorem packedExtension (p : V → K → ℕ) (E : Finset (Sym2 V))
    (hd : ∀ x, (Finset.univ.filter fun a : E => x ∈ a.val).card ≤ 6)
    (hp : ∀ x y, dot (p x) (p y) ≤ 9*109) :
    ∃ fresh : V → (E × Fin 4 ⊕ V × Fin 4) → ℕ,
      let c := fun x => Sum.elim (p x) (fresh x)
      (∀ x, dot (c x) (c x) = 9*1796) ∧
      (∀ x y, x ≠ y → dot (c x) (c y) =
        if s(x,y) ∈ E then 9*228 else dot (p x) (p y)) ∧
      (∀ x (u : K → ℕ), dot (Sum.elim u 0) (c x) = dot u (p x)) := by
  let pad := fun x => 9*1796 - (dot (p x) (p x) + spent p E x)
  let one := fun x y : V => if x = y then 1 else 0
  obtain ⟨T,_,hT⟩ := compress fun a : E => width p a.val
  obtain ⟨P,_,hP⟩ := compress pad
  refine ⟨fun x => Sum.elim (T (incidence E x)) (P (one x)),?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [dotAppend,dotAppend,hT,hP]
    have r : (∑ y, pad y * one x y * one x y) = pad x := by
      rw [Finset.sum_eq_single x]
      · simp [one]
      · exact fun y _ hy => by simp [one,Ne.symm hy]
      · simp
    rw [r]
    change dot (p x) (p x) + (spent p E x + pad x) = _
    have a := spentBound p E x (hd x)
    have b := hp x x
    unfold pad
    omega
  · intro x y h
    rw [dotAppend,dotAppend,hT,hP,commonBlock p E h]
    have r : (∑ z, pad z * one x z * one y z) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : x = z
      · subst z
        simp [one,Ne.symm h]
      · simp [one,hz]
    rw [r,add_zero]
    have q := hp x y
    split <;> omega
  · intro x u
    rw [dotAppend]
    simp [dot]


/-- Squared Euclidean length of the difference on actual coordinates. -/
def sq (x y : K → ℕ) : ℚ :=
  ∑ i, ((x i : ℚ)/3 - (y i : ℚ)/3)^2

theorem euclidean (x y : K → ℕ) (hx : dot x x = 9*1796) (hy : dot y y = 9*1796) :
    9*sq x y = 9*3592 - 2*(dot x y : ℚ) := by
  have u : 9*sq x y = (dot x x : ℚ) + dot y y - 2*(dot x y : ℚ) := by
    simp only [dot,sq,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [u,hx,hy]
  norm_num

theorem euclideanGap (x y : K → ℕ) (hx : dot x x = 9*1796) (hy : dot y y = 9*1796) :
    (dot x y = 9*228 → sq x y = 56^2) ∧
    (dot x y = 9*114 → sq x y = 58^2) ∧
    (dot x y < 9*114 → 58^2 < sq x y) := by
  have d := euclidean x y hx hy
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h] at d
    norm_num at d
    linarith
  · intro h
    rw [h] at d
    norm_num at d
    linarith
  · intro h
    have t : (dot x y : ℚ) < 9*114 := by exact_mod_cast h
    linarith

/-- Exact plateau realization on arbitrary fresh vertices, leaving all
    previously supplied old-to-new products unchanged. -/
theorem realizeFresh (p : V → K → ℕ) (E : Finset (Sym2 V))
    (hd : ∀ x, (Finset.univ.filter fun a : E => x ∈ a.val).card ≤ 6)
    (hp : ∀ x y, dot (p x) (p y) ≤ 9*109) :
    ∃ fresh : V → (E × Fin 4 ⊕ V × Fin 4) → ℕ,
      let c := fun x => Sum.elim (p x) (fresh x)
      (∀ x, dot (c x) (c x) = 9*1796) ∧
      (∀ x y, x ≠ y →
        if s(x,y) ∈ E then sq (c x) (c y) = 56^2 else 58^2 < sq (c x) (c y)) ∧
      (∀ x (u : K → ℕ), dot (Sum.elim u 0) (c x) = dot u (p x)) := by
  obtain ⟨fresh,norm,edges,mixed⟩ := packedExtension p E hd hp
  refine ⟨fresh,norm,?_,mixed⟩
  intro x y h
  have a := edges x y h
  have b := euclideanGap _ _ (norm x) (norm y)
  split
  · rename_i positive
    rw [if_pos positive] at a
    exact b.1 a
  · rename_i negative
    rw [if_neg negative] at a
    apply b.2.2
    rw [a]
    exact (hp x y).trans_lt (by decide)



end
section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {n i j : ℕ} {η e : ℝ} {f : ℕ → ℕ → Perm α}

/-- Products on the first i boundary steps. -/
def traverse (q : ℕ → Perm α) : ℕ → Perm α
  | 0 => 1
  | a+1 => traverse q a * q a

def boundary (f : ℕ → ℕ → Perm α) (n i : ℕ) : Perm α :=
  f i ((i+1)%n)

/-- Integrate the boundary data and the measured radial data on the tree. -/
def potential (f : ℕ → ℕ → Perm α) (q : ℕ → Perm α) (n i : ℕ) : Perm α :=
  if i < n then traverse q i
  else if i < 2*n then traverse q (i-n) * f (i-n) i
  else traverse q (i-2*n) * f (i-2*n) (i-n) * f (i-n) i

def gauge (f : ℕ → ℕ → Perm α) (t : ℕ → Perm α) (i j : ℕ) : Perm α :=
  t i * f i j * (t j)⁻¹

def flat (t : ℕ → Perm α) (i j : ℕ) : Perm α := (t i)⁻¹*t j

omit [Fintype α] [DecidableEq α] in
/-- Unfolded polygons never require equal potentials on repeated visits. -/
theorem flatRules (t : ℕ → Perm α) :
    (∀ i j, flat t i j = (flat t j i)⁻¹) ∧
    (∀ i j k, flat t i j * flat t j k = flat t i k) := by
  unfold flat
  constructor <;> intros <;> group

omit [Fintype α] [DecidableEq α] in
theorem gaugeReverse (t : ℕ → Perm α) (h : ∀ x y, f x y = (f y x)⁻¹) (i j : ℕ) :
    gauge f t i j = (gauge f t j i)⁻¹ := by
  unfold gauge
  rw [h i j]
  group

theorem gaugeFace (t : ℕ → Perm α) {k : ℕ} (h : Face f η i j k) :
    Face (gauge f t) η i j k := by
  unfold Face gauge
  rw [show t i * f i j * (t j)⁻¹ * (t j * f j k * (t k)⁻¹)
       = t i * (f i j * f j k) * (t k)⁻¹ by group,hamming_right,hamming_left]
  exact h

theorem gaugeSector (t : ℕ → Perm α) (h : Sector f n η i j) :
    Sector (gauge f t) n η i j :=
  ⟨gaugeFace t h.1,gaugeFace t h.2.1,gaugeFace t h.2.2.1,gaugeFace t h.2.2.2⟩

theorem gaugeCost (f : ℕ → ℕ → Perm α) (t : ℕ → Perm α) (i j : ℕ) :
    move (gauge f t i j) = hamming (f i j) (flat t i j) := by
  unfold move gauge flat
  rw [← hamming_left (t i) (f i j),mul_inv_cancel_left,← hamming_right (t j)⁻¹ (t i * f i j) (t j),
    mul_inv_cancel]

variable {q : ℕ → Perm α}

omit [Fintype α] [DecidableEq α] in
theorem integrate (f : ℕ → ℕ → Perm α) (q : ℕ → Perm α) (hi : i < n) :
    potential f q n i = traverse q i ∧
    potential f q n (n+i) = traverse q i * f i (n+i) ∧
    potential f q n (2*n+i) = traverse q i * f i (n+i) * f (n+i) (2*n+i) := by
  unfold potential
  rw [if_pos hi, if_neg (show ¬n+i < n by omega), if_pos (show n+i < 2*n by omega),
    if_neg (show ¬2*n+i < n by omega),if_neg (show ¬2*n+i < 2*n by omega),
    show n+i-n=i by omega,show 2*n+i-2*n=i by omega,show 2*n+i-n=n+i by omega]
  exact ⟨rfl,rfl,rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem radialGauge (f : ℕ → ℕ → Perm α) (q : ℕ → Perm α) (hi : i < n) :
    Radial (gauge f (potential f q n)) n i := by
  obtain ⟨a,b,c⟩ := integrate f q hi
  unfold Radial gauge
  rw [a,b,c,mul_inv_cancel,mul_inv_cancel]
  exact ⟨rfl,rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem integrateStep (f : ℕ → ℕ → Perm α) (q : ℕ → Perm α) (hi : i+1 < n) :
    flat (potential f q n) i (i+1) = q i := by
  rw [flat,(integrate f q (show i < n by omega)).1,(integrate f q hi).1,
    traverse,inv_mul_cancel_left]

omit [Fintype α] [DecidableEq α] in
theorem integrateClose (f : ℕ → ℕ → Perm α) (hc : traverse q n = 1) (hi : i < n) :
    boundary (flat (potential f q n)) n i = q i := by
  unfold boundary
  by_cases step : i+1 < n
  · rw [Nat.mod_eq_of_lt step,integrateStep f q step]
  · have last : i+1=n := by omega
    have h : traverse q i * q i = 1 := by
      change traverse q (i+1) = 1
      rw [last,hc]
    rw [last,Nat.mod_self,flat,(integrate f q hi).1,
      (integrate f q (show 0 < n by omega)).1,traverse,← h,inv_mul_cancel_left]

omit [Fintype α] [DecidableEq α] in
theorem readSeam (f : ℕ → ℕ → Perm α) (hn : 0 < n) :
    gauge f (potential f (boundary f n) n) (n-1) 0 = traverse (boundary f n) n := by
  have e : traverse (boundary f n) n =
      traverse (boundary f n) (n-1) * f (n-1) 0 := by
    have h := show traverse (boundary f n) (n-1+1) =
        traverse (boundary f n) (n-1) * boundary f n (n-1) by rw [traverse]
    unfold boundary at *
    rw [show n-1+1=n by omega,Nat.mod_self] at h
    exact h
  unfold gauge
  rw [(integrate f _ (show n-1 < n by omega)).1,(integrate f _ hn).1,
    traverse,inv_one,mul_one,e]

variable [Nonempty α]

/-- A boundary defect of the input on any unfolded two-ring disk is bounded
    by 58 times the worst triangle defect, with no tree assumptions. -/
theorem boundaryEstimate (hn : 4 ≤ n) (hn' : n ≤ 12) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c)) :
    move (traverse (boundary f n) n) ≤ 58*η := by
  let t := potential f (boundary f n) n
  rw [← readSeam f (show 0<n by omega)]
  refine seamBound hn hn' hη (gaugeReverse t rev) (fun _ h => radialGauge _ _ h)
    ?_ (fun a b h h' => gaugeSector t (rings a b h h'))
    (fun a b c ha hb hc h => gaugeFace t (ears a b c ha hb hc h))
  intro a h
  unfold gauge
  rw [(integrate f _ (show a<n by omega)).1,(integrate f _ h).1,traverse]
  have s : boundary f n a = f a (a+1) := by rw [boundary,Nat.mod_eq_of_lt h]
  rw [s,mul_inv_cancel]

/-- One orientation for each radial edge and ring sector, together with
    all inner chords. The inner seam may appear in both orientations. -/
def Forward (n x y : ℕ) : Prop :=
  (∃ i, i < n ∧ ((x,y) = (i,n+i) ∨ (x,y) = (n+i,2*n+i))) ∨
  (∃ i j, i < n ∧ j = (i+1)%n ∧
    ((x,y) = (i,j) ∨ (x,y) = (j,n+i) ∨ (x,y) = (n+i,n+j) ∨
     (x,y) = (n+j,2*n+i) ∨ (x,y) = (2*n+i,2*n+j))) ∨
  (∃ i j, i < j ∧ j < n ∧ Chord n i j ∧ (x,y) = (2*n+i,2*n+j))

def DiskEdge (n x y : ℕ) : Prop := Forward n x y ∨ Forward n y x

theorem everyEdge (hn : 4 ≤ n) (hn' : n ≤ 12) (he : 0 ≤ e) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rad : ∀ a, a < n → Radial f n a)
    (outer : ∀ a, a+1 < n → move (f a (a+1)) ≤ e)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c)) :
    ∀ x y, DiskEdge n x y → move (f x y) ≤ 11*e + 58*η := by
  obtain ⟨s,t⟩ := diskBound hn hn' he hη rev rad outer rings ears
  have dir : ∀ x y, Forward n x y → move (f x y) ≤ 11*e+58*η := by
    intro x y h
    rcases h with ⟨a,ha,h⟩|⟨a,b,ha,hb,h⟩|⟨a,b,ha,hb,hc,h⟩
    · obtain ⟨u,v⟩ := rad a ha
      rcases h with h|h <;> cases h <;> simp [u,v,move,hamming_self] <;> positivity
    · obtain ⟨u,v,w,p,r⟩ := s a b ha hb
      rcases h with h|h|h|h|h <;> cases h <;> assumption
    · cases h
      linarith only [hη,t a b ha hb hc]
  intro x y h
  rcases h with h|h
  · exact dir x y h
  · rw [rev x y,moveFlip]
    exact dir y x h

/-- Any exactly closing boundary assignment near the original extends to
    a flat labeling on the whole disk, with the uniform edge estimate. -/
theorem extendDisk (hn : 4 ≤ n) (hn' : n ≤ 12) (he : 0 ≤ e) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c))
    (close : traverse q n = 1)
    (near : ∀ a, a < n → hamming (boundary f n a) (q a) ≤ e) :
    ∃ g : ℕ → ℕ → Perm α,
      (∀ a b, g a b = (g b a)⁻¹) ∧
      (∀ a b c, g a b * g b c = g a c) ∧
      (∀ a, a < n → boundary g n a = q a) ∧
      (∀ a b, DiskEdge n a b → hamming (f a b) (g a b) ≤ 11*e+58*η) := by
  let t := potential f q n
  refine ⟨flat t,(flatRules t).1,(flatRules t).2,fun a h => integrateClose f close h,?_⟩
  have tree : ∀ a, a+1 < n → move (gauge f t a (a+1)) ≤ e := by
    intro a ha
    rw [gaugeCost,integrateStep f q ha]
    have z := near a (by omega)
    rwa [boundary,Nat.mod_eq_of_lt ha] at z
  have h := everyEdge hn hn' he hη (gaugeReverse t rev) (fun _ h => radialGauge _ _ h)
    tree (fun a b ha hb => gaugeSector t (rings a b ha hb))
    (fun a b c ha hb hc hd => gaugeFace t (ears a b c ha hb hc hd))
  intro a b haf
  rw [← gaugeCost]
  exact h a b haf

/-- Use the theorem on the old graph once. Its only output needed here is a
    close, exactly closed boundary for each disk at the old test score. -/
theorem glueEstimate (hn : 4 ≤ n) (hn' : n ≤ 12) (hη : 0 ≤ η)
    (rev : ∀ a b, f a b = (f b a)⁻¹)
    (rings : ∀ a b, a < n → b = (a+1)%n → Sector f n η a b)
    (ears : ∀ a b c, a < b → b < c → c < n → Ear n a b c →
      Face f η (2*n+a) (2*n+b) (2*n+c))
    {A : ℝ} (hA : 0 ≤ A)
    (repair : move (traverse (boundary f n) n) ≤ 58*η →
      traverse q n = 1 ∧ ∀ a, a < n → hamming (boundary f n a) (q a) ≤ A*(58*η)) :
    ∃ g : ℕ → ℕ → Perm α,
      (∀ a b, g a b = (g b a)⁻¹) ∧
      (∀ a b c, g a b * g b c = g a c) ∧
      (∀ a, a < n → boundary g n a = q a) ∧
      (∀ a b, DiskEdge n a b → hamming (f a b) (g a b) ≤ 58*(1+11*A)*η) := by
  obtain ⟨close,near⟩ := repair (boundaryEstimate hn hn' hη rev rings ears)
  rw [show 58*(1+11*A)*η = 11*(A*(58*η))+58*η by ring]
  exact extendDisk hn hn' (by positivity) hη rev rings ears close near

end


section
variable {O K R V : Type} [Fintype K] [Fintype O] [DecidableEq O]

theorem dotUpper (x y : K → ℕ) {u : ℕ} (hx : dot x x ≤ u) (hy : dot y y ≤ u) :
    dot x y ≤ u := by
  have h : 2*dot x y ≤ dot x x + dot y y := by
    rw [dot,dot,dot,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg ((x i : ℤ)-(y i : ℤ))]
  omega

def tone (c : Fin 3) (d : Fin 3) : ℕ :=
  if c=d then 18 else if d=0 then 9 else 0

def cut (m : Fin 3 → ℕ) (c : Fin 3) : ℕ := (9*228 - dot (tone c) m)/3

theorem cutValues (m : Fin 3 → ℕ) (c : Fin 3) (h : m c = 18)
    (r : ∀ i, m i = 9 ∨ m i = 18) :
    cut m c ≤ 576 ∧ dot (tone c) m + 3*cut m c = 9*228 ∧
    (cut m c = 576 ∨ cut m c = (9*228 - (324+9*m 0))/3) := by
  have a := r 0
  fin_cases c <;> simp +decide [cut,dot,Fin.sum_univ_three,tone] at h ⊢ <;> omega

theorem paletteBound (m : Fin 3 → ℕ) (c : Fin 3)
    (r : ∀ i, m i = 9 ∨ m i = 18) :
    dot (tone c) m ≤ 9*54 ∧ dot (tone c) (tone c) ≤ 9*45 := by
  have a := r 0
  have b := r 1
  have d := r 2
  fin_cases c <;> simp +decide [dot,Fin.sum_univ_three,tone] <;> omega

def prefixPad (v : O) (k : ℕ) (p : O × Fin 576) : ℕ :=
  if v = p.1 then if p.2.val < k then 1 else 0 else 0

def ownerPad (v : O) (p : O × Fin 576) : ℕ := if v = p.1 then 3 else 0

theorem countPrefix {k : ℕ} (h : k ≤ 576) :
    (∑ i : Fin 576, if i.val < k then (1:ℕ) else 0) = k := by
  have t : (Finset.range 576).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1:ℕ) else 0),
    Finset.sum_boole,t,Finset.card_range,Nat.cast_id]

theorem selfPad (v : O) (k : ℕ) (hk : k ≤ 576) :
    dot (prefixPad v k) (prefixPad v k) = k := by
  rw [dot,Fintype.sum_prod_type,Finset.sum_eq_single v]
  · refine Eq.trans ?_ (countPrefix hk)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < k <;> simp [prefixPad,h]
  · exact fun y _ h => by simp [prefixPad,Ne.symm h]
  · simp

theorem mixedPad (v w : O) (k : ℕ) (hk : k ≤ 576) :
    dot (prefixPad v k) (ownerPad w) = if v=w then 3*k else 0 := by
  rw [dot,Fintype.sum_prod_type,Finset.sum_eq_single v]
  · by_cases h : v=w
    · subst w
      rw [if_pos rfl]
      refine Eq.trans ?_ (congrArg (fun q => 3*q) (countPrefix hk))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < k <;> simp [prefixPad,ownerPad,hi]
    · simp [ownerPad,h,Ne.symm h]
  · exact fun y _ h => by simp [prefixPad,Ne.symm h]
  · simp


/-- The K summand holds every old coordinate outside the palette and the
    first 576 units of each separate ordinary pad. It may include moving
    coordinates, without any restriction on their old values. -/
def oldOwner (m : O → Fin 3 → ℕ) (v : O) (r : K → ℕ) :
    ((Fin 3 ⊕ O × Fin 576) ⊕ K) → ℕ :=
  Sum.elim (Sum.elim (m v) (ownerPad v)) r

def oldColor (O : Type) (c : Fin 3) (r : K → ℕ) :
    ((Fin 3 ⊕ O × Fin 576) ⊕ K) → ℕ :=
  Sum.elim (Sum.elim (fun d => if c=d then 114 else 0) 0) r

def attach (K : Type) (m : O → Fin 3 → ℕ) (u : Option (O × Fin 3)) :
    ((Fin 3 ⊕ O × Fin 576) ⊕ K) → ℕ :=
  match u with
  | none => Sum.elim (Sum.elim ![9,0,0] 0) 0
  | some (v,c) => Sum.elim (Sum.elim (tone c) (prefixPad v (cut (m v) c))) 0

def desired (m : O → Fin 3 → ℕ) (u : Option (O × Fin 3)) : Prop :=
  ∀ v c, u = some (v,c) → m v c = 18

theorem zeroDot (x : K → ℕ) : dot 0 x = 0 := by simp [dot]

theorem attachSize (m : O → Fin 3 → ℕ) (r : ∀ v i, m v i = 9 ∨ m v i = 18)
    {u : Option (O × Fin 3)} (h : desired m u) :
    dot (attach K m u) (attach K m u) ≤ 9*109 := by
  rcases u with _|⟨v,c⟩
  · simp [attach,dot,Fin.sum_univ_three,Fintype.sum_sum_type]
  · have hc := cutValues (m v) c (h v c rfl) (r v)
    have hp := (paletteBound (m v) c (r v)).2
    rw [attach,dotAppend,dotAppend,zeroDot,selfPad v _ hc.1]
    omega

theorem attachOwner (m : O → Fin 3 → ℕ) (r : ∀ v i, m v i = 9 ∨ m v i = 18)
    {u : Option (O × Fin 3)} (h : desired m u) (w : O) (z : K → ℕ) :
    if u.map Prod.fst = some w then dot (attach K m u) (oldOwner m w z) = 9*228
    else dot (attach K m u) (oldOwner m w z) ≤ 9*54 := by
  rcases u with _|⟨v,c⟩
  · simp only [attach,oldOwner,dotAppend,zeroDot,Option.map_none,reduceCtorEq,
      if_false,add_zero]
    have a := r w 0
    simp [dot,Fin.sum_univ_three]
    omega
  · have hc := cutValues (m v) c (h v c rfl) (r v)
    have hp := (paletteBound (m w) c (r w)).1
    simp only [attach,oldOwner,dotAppend,mixedPad _ _ _ hc.1,zeroDot,add_zero,
      Option.map_some,Option.some.injEq]
    by_cases hv : v=w
    · subst w
      simpa using hc.2.1
    · simpa [hv] using hp

theorem attachColor (m : O → Fin 3 → ℕ) (u : Option (O × Fin 3)) (d : Fin 3)
    (z : K → ℕ) :
    dot (attach K m u) (oldColor O d z) =
      if u.map Prod.snd = some d then 9*228 else if d=0 then 9*114 else 0 := by
  rcases u with _|⟨v,c⟩
  · rw [attach,oldColor,dotAppend,dotAppend,zeroDot,zeroDot]
    fin_cases d <;> simp +decide [dot]
  · rw [attach,oldColor,dotAppend,dotAppend,dotFlip _ 0,zeroDot,zeroDot]
    fin_cases d <;> fin_cases c <;> simp +decide [dot,tone]

/-- Appending zeroes cannot change even one old distance. -/
theorem preserveOld (x y : K → ℕ) (R : Type) [Fintype R] :
    sq (Sum.elim x (0 : R → ℕ)) (Sum.elim y 0) = sq x y := by
  simp [sq,Fintype.sum_sum_type]

variable [Fintype V] [DecidableEq V]

/-- Realize a specific family of new disks over any old layout having the
    prescribed palette and disjoint owner pads. A vertex with no tag is an
    inner vertex. Repetition of a collar tag is unrestricted. Exact distances
    are obtained on all pairs for which the corresponding old norm is fixed.
    K may carry the remaining coordinates of either old layout. -/
theorem realizeDisks (m : O → Fin 3 → ℕ) (r : ∀ v i, m v i = 9 ∨ m v i = 18)
    (tag : V → Option (O × Fin 3)) (dem : ∀ x, desired m (tag x))
    (E : Finset (Sym2 V))
    (hd : ∀ x, (Finset.univ.filter fun a : E => x ∈ a.val).card ≤ 6) :
    ∃ fresh : V → (E × Fin 4 ⊕ V × Fin 4) → ℕ,
      let c := fun x => Sum.elim (attach K m (tag x)) (fresh x)
      (∀ x, dot (c x) (c x) = 9*1796) ∧
      (∀ x y, x ≠ y →
        if s(x,y) ∈ E then sq (c x) (c y) = 56^2 else 58^2 < sq (c x) (c y)) ∧
      (∀ x w (z : K → ℕ), dot (oldOwner m w z) (oldOwner m w z) = 9*1796 →
        if (tag x).map Prod.fst = some w then sq (Sum.elim (oldOwner m w z) 0) (c x) = 56^2
        else 58^2 < sq (Sum.elim (oldOwner m w z) 0) (c x)) ∧
      (∀ x d (z : K → ℕ), dot (oldColor O d z) (oldColor O d z) = 9*1796 →
        if (tag x).map Prod.snd = some d then sq (Sum.elim (oldColor O d z) 0) (c x) = 56^2
        else if d=0 then sq (Sum.elim (oldColor O d z) 0) (c x) = 58^2
        else 58^2 < sq (Sum.elim (oldColor O d z) 0) (c x)) := by
  obtain ⟨fresh,norm,edges,mixed⟩ := realizeFresh (fun x => attach K m (tag x)) E hd
    (fun x y => dotUpper _ _ (attachSize m r (dem x)) (attachSize m r (dem y)))
  refine ⟨fresh,norm,edges,?_,?_⟩
  · intro x w z h
    have hp := attachOwner m r (dem x) w z
    have old : dot (Sum.elim (oldOwner m w z) (0 : (E × Fin 4 ⊕ V × Fin 4) → ℕ))
        (Sum.elim (oldOwner m w z) 0) = 9*1796 := by rw [dotAppend,zeroDot,h,add_zero]
    have g := euclideanGap _ _ old (norm x)
    rw [mixed,dotFlip (oldOwner m w z)] at g
    split
    · rename_i yes
      rw [if_pos yes] at hp
      exact g.1 hp
    · rename_i no
      rw [if_neg no] at hp
      exact g.2.2 (hp.trans_lt (by decide))
  · intro x d z h
    have old : dot (Sum.elim (oldColor O d z) (0 : (E × Fin 4 ⊕ V × Fin 4) → ℕ))
        (Sum.elim (oldColor O d z) 0) = 9*1796 := by rw [dotAppend,zeroDot,h,add_zero]
    have g := euclideanGap _ _ old (norm x)
    rw [mixed,dotFlip (oldColor O d z),attachColor] at g
    split
    · rename_i yes
      rw [if_pos yes] at g
      exact g.1 rfl
    · rename_i no
      rw [if_neg no] at g
      split
      · rename_i yes
        rw [if_pos yes] at g
        exact g.2.1 rfl
      · rename_i no'
        rw [if_neg no'] at g
        exact g.2.2 (by decide)

end



/-- Consecutive indices in the positive cyclic direction. -/
def Next (n i j : ℕ) : Prop := i+1=j ∨ (i+1=n ∧ j=0)

/-- Local fresh graph in increasing order. Collars have indices below n,
    the inner vertices have indices n through 2n-1. -/
def Linked (n x y : ℕ) : Prop :=
    (y < n ∧ (Next n x y ∨ Next n y x)) ∨
    (x < n ∧ n ≤ y ∧ (x=y-n ∨ Next n (y-n) x)) ∨
    (n ≤ x ∧ Chord n (x-n) (y-n))

/-- Exactly the two annular face types with no old vertices, and the ears. -/
def FreshFace (n x y z : ℕ) : Prop :=
    (y < n ∧ n ≤ z ∧ ((Next n x y ∧ z=n+x) ∨ (Next n y x ∧ z=n+y))) ∨
    (x < n ∧ n ≤ y ∧
      ((Next n (y-n) (z-n) ∧ x=z-n) ∨ (Next n (z-n) (y-n) ∧ x=y-n))) ∨
    (n ≤ x ∧ Ear n (x-n) (y-n) (z-n))

set_option maxHeartbeats 800000 in
theorem freshFlag {n x y z : ℕ} (hn : 4 ≤ n) (xy : x < y) (yz : y < z) (h : z < 2*n) :
    (Linked n x y ∧ Linked n y z ∧ Linked n x z) ↔ FreshFace n x y z := by
  by_cases a : x < n <;> by_cases b : y < n <;> by_cases c : z < n <;>
    simp only [Linked,FreshFace,Next,Chord,Ear,← not_lt,a,b,c,not_true,not_false_eq_true,
      false_and,and_false,true_and,false_or,or_false,iff_false] <;> omega

theorem freshNoFour {n x y z w : ℕ} (hn : 4 ≤ n) (xy : x < y) (yz : y < z)
    (zw : z < w) (h : w < 2*n) (a : Linked n x y) (b : Linked n x z)
    (c : Linked n x w) (d : Linked n y z) (e : Linked n y w) (f : Linked n z w) :
    False := by
  have p := (freshFlag hn xy yz (zw.trans h)).mp ⟨a,d,b⟩
  have q := (freshFlag hn xy (yz.trans zw) h).mp ⟨a,e,c⟩
  have r := (freshFlag hn yz zw h).mp ⟨d,f,e⟩
  unfold FreshFace Next Ear at p q r
  omega

/-- For triangles touching old vertices, the collar always determines the
    two incident visits. Extra adjacencies between unrelated old vertices
    do not change these possibilities. -/
theorem twoOld {V : Type*} {a b v w : V} (hab : a ≠ b)
    (p : a=v ∨ a=w) (q : b=v ∨ b=w) :
    (a=v ∧ b=w) ∨ (a=w ∧ b=v) := by
  rcases p with h|h <;> rcases q with g|g
  · exact False.elim (hab (h.trans g.symm))
  · exact Or.inl ⟨h,g⟩
  · exact Or.inr ⟨h,g⟩
  · exact False.elim (hab (h.trans g.symm))

/-- Explicit list of possible neighbors. Extras or repetitions are harmless. -/
def slots (n x : ℕ) : Finset ℕ :=
  if x < n then
    {if x=0 then n-1 else x-1, if x+1=n then 0 else x+1, n+x,
     if x=0 then 2*n-1 else n+(x-1)}
  else
    {x-1,x+1,3*n-1-x,3*n-x,x-n,if x+1=2*n then 0 else x+1-n}

theorem slotsBound (n x : ℕ) : (slots n x).card ≤ 6 := by
  unfold slots
  split <;> repeat' first
    | apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
    | simp

theorem slotsCover {n x y : ℕ} (hx : x < 2*n) (hy : y < 2*n)
    (h : (x < y ∧ Linked n x y) ∨ (y < x ∧ Linked n y x)) :
    y ∈ slots n x := by
  unfold Linked Next Chord at h
  unfold slots
  split <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
    split_ifs <;> omega

/-- One local indexing for the fresh neighbors of a vertex suffices, with
    no restriction on the number of other disks or repeated old visits. -/
theorem degreeSix {V : Type} [DecidableEq V] (E : Finset (Sym2 V))
    {n x : ℕ} (hx : x < 2*n) (atVertex : ℕ → V)
    (localEdges : ∀ a : E, atVertex x ∈ a.val →
      ∃ y, y < 2*n ∧ ((x < y ∧ Linked n x y) ∨ (y < x ∧ Linked n y x)) ∧
        a.val = s(atVertex x,atVertex y)) :
    (Finset.univ.filter fun a : E => atVertex x ∈ a.val).card ≤ 6 := by
  let set := (slots n x).image (fun y => s(atVertex x,atVertex y))
  have b : set.card ≤ 6 := Finset.card_image_le.trans (slotsBound n x)
  refine le_trans ?_ b
  apply Finset.card_le_card_of_injOn (fun a : E => a.val)
  · intro a ha
    obtain ⟨y,hy,p,q⟩ := localEdges a (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨y,slotsCover hx hy p,q.symm⟩
  · exact fun _ _ _ _ h => Subtype.ext h


theorem noThreeCollars {n x y z : ℕ} (hn : 4 ≤ n) (xy : x < y) (yz : y < z)
    (hz : z < n) (a : Linked n x y) (b : Linked n y z) (c : Linked n x z) :
    False := by
  have t := (freshFlag hn xy yz (show z<2*n by omega)).mp ⟨a,b,c⟩
  unfold FreshFace at t
  omega

end Switch.DiskGeometry
