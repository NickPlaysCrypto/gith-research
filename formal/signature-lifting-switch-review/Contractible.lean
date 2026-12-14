import H1Methods.Switch.OneRelation
import H1Methods.Switch.Repair
import Mathlib.Tactic.Group

/-!
The old word retraction, the two conjugators, the three checkpoint identity
and its quantitative consequence. The graph incidence and choice of paths
are mathematically separate obligations. See PROOF.md.
-/
namespace Switch.Contractible
open Equiv Switch.Amplify
variable {G : Type} [Group G]

/-- No homomorphic section to a free group can split off a group with
    a nontrivial element invisible in all finite permutation images. -/
theorem noSection {X : Type} (g : G) (ng : g ≠ 1)
    (blind : ∀ (T : Type) [Fintype T] (ρ : G →* Perm T), ρ g = 1)
    (p : FreeGroup X →* G) (s : G →* FreeGroup X)
    (right : ∀ a, p (s a) = a) : False := by
  classical
  obtain ⟨T,f,h⟩ := Switch.FreeSofic.separate ({s g, 1} : Finset (FreeGroup X))
  have eq : f (s g) = f 1 := by
    rw [map_one]
    exact blind T (f.comp s)
  have hh : s g = 1 := h (by simp) (by simp) eq
  exact ng (by rw [← right g, hh, map_one])

/-- A word identity on all finite symmetric groups is a free identity. -/
theorem finiteLaw {X : Type} (w : FreeGroup X)
    (law : ∀ (T : Type) [Fintype T] (ρ : FreeGroup X →* Perm T), ρ w = 1) :
    w = 1 := by
  classical
  obtain ⟨T,f,h⟩ := Switch.FreeSofic.separate ({w, 1} : Finset (FreeGroup X))
  apply h (by simp) (by simp)
  rw [law T f, map_one]

/-- A faithful model of the first copy, sufficient for embedding the hard input. -/
def firstCopy (G : Type) [Group G] : G →* Perm (G × G) where
  toFun g := { toFun := fun p => (g*p.1,p.2)
               invFun := fun p => (g⁻¹*p.1,p.2)
               left_inv := by intro p; simp
               right_inv := by intro p; simp }
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

def shear (G : Type) [Group G] : Perm (G × G) where
  toFun p := (p.1,p.1⁻¹*p.2)
  invFun p := (p.1,p.1*p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem faithful : Function.Injective (firstCopy G) := by
  intro x y h
  have he := congrArg (fun f : Perm (G × G) => (f (1,1)).1) h
  change x * 1 = y * 1 at he
  simpa using he

theorem shearRelation (g : G) :
    (shear G)⁻¹ * firstCopy G g * shear G =
      firstCopy G g * ((prodComm G G)⁻¹ * firstCopy G g * prodComm G G) := by
  ext p
  · rfl
  · change g * p.1 * (p.1⁻¹ * p.2) = g * p.2
    group

theorem commuteRelation (g h : G) :
    Commute (firstCopy G g) ((prodComm G G)⁻¹ * firstCopy G h * prodComm G G) := by
  rfl

/-- Products extend the relation where the second copy commutes with the first. -/
theorem mulMitosis {x y d e : G}
    (hx : d⁻¹*x*d = x*(e⁻¹*x*e)) (hy : d⁻¹*y*d = y*(e⁻¹*y*e))
    (hc : Commute (e⁻¹*x*e) y) :
    d⁻¹*(x*y)*d = (x*y)*(e⁻¹*(x*y)*e) := by
  calc
    _ = (d⁻¹*x*d)*(d⁻¹*y*d) := by group
    _ = x*((e⁻¹*x*e)*y)*(e⁻¹*y*e) := by rw [hx, hy]; simp [mul_assoc]
    _ = _ := by rw [hc.eq]; group

theorem invMitosis {x d e : G}
    (hx : d⁻¹*x*d = x*(e⁻¹*x*e)) (hc : Commute (e⁻¹*x*e) x) :
    d⁻¹*x⁻¹*d = x⁻¹*(e⁻¹*x⁻¹*e) := by
  calc
    _ = (d⁻¹*x*d)⁻¹ := by group
    _ = _ := by rw [hx, ← hc.eq]; group

theorem listMitosis {d e : G} (xs : List G)
    (hm : ∀ x ∈ xs, d⁻¹*x*d = x*(e⁻¹*x*e))
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, Commute (e⁻¹*x*e) y) :
    d⁻¹*xs.prod*d = xs.prod*(e⁻¹*xs.prod*e) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    apply mulMitosis (hm x (by simp))
      (ih (fun y hy => hm y (by simp [hy]))
          (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb])))
    exact Commute.list_prod_right xs _ fun y hy => hc x (by simp) y (by simp [hy])

/-- The actual word read by six AB paths. No finite-image assumption. -/
theorem checkpointIdentity (a b d e : G)
    (h : d⁻¹*(a⁻¹*b)*d = (a⁻¹*b)*(e⁻¹*(a⁻¹*b)*e)) :
    (a*d)⁻¹*(b*d) = (a⁻¹*b)*((a*e)⁻¹*(b*e)) := by
  simpa only [mul_inv_rev, mul_assoc] using h

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
theorem inverseDistance (x y : Perm α) :
    hamming x⁻¹ y⁻¹ = hamming x y := by
  rw [← hamming_left x, ← hamming_right y]
  simp [hamming_symm]

theorem productDistance (a b c d : Perm α) :
    hamming (a*b) (c*d) ≤ hamming a c + hamming b d := by
  simpa only [hamming_left, hamming_right] using hamming_tri (a*b) (c*b) (c*d)

theorem ratioDistance (a b c d : Perm α) :
    hamming (a⁻¹*b) (c⁻¹*d) ≤ hamming a c + hamming b d := by
  simpa only [inverseDistance] using productDistance a⁻¹ b c⁻¹ d

omit [Nonempty α] in
theorem moveRatio (a b : Perm α) : move (a⁻¹*b) = hamming a b := by
  unfold move
  rw [← hamming_left a]
  simp [hamming_symm]

/-- If two nearby copies of g satisfy D = g E approximately, g is small. -/
theorem cancelEstimate (g d e : Perm α) :
    move g ≤ hamming d (g*e) + hamming d g + hamming e g := by
  have i := hamming_tri g d (g*e)
  have j := hamming_tri g (g*e) (g*g)
  rw [hamming_symm g d] at i
  have t : hamming g (g*g) = move g := by
    simpa [move, hamming_symm] using hamming_left g 1 g
  rw [t, hamming_left] at j
  linarith only [i,j]

theorem checkpointBound (a b c d e f : Perm α) {ε h : ℝ}
    (ht : hamming (c⁻¹*d) ((a⁻¹*b)*(e⁻¹*f)) ≤ ε)
    (hc : hamming c a ≤ 2*h) (hd : hamming d b ≤ 2*h)
    (he : hamming e a ≤ 2*h) (hf : hamming f b ≤ 2*h) :
    hamming a b ≤ ε + 8*h := by
  rw [← moveRatio]
  linarith only [ht,hc,hd,he,hf,ratioDistance c d a b,ratioDistance e f a b,
    cancelEstimate (a⁻¹*b) (c⁻¹*d) (e⁻¹*f)]

theorem prefixBound (root a b q : Perm α) {ε h : ℝ}
    (step : ε ≤ h) (left : hamming root a ≤ 5*h)
    (mid : hamming a b ≤ ε + 8*h) (right : hamming b q ≤ 5*h) :
    hamming root q ≤ 19*h := by
  linarith only [step,left,mid,right,hamming_tri root a b,hamming_tri root b q]

theorem suffixBound (a b c : Perm α) {ε h : ℝ}
    (hh : 0 ≤ h) (le : ε ≤ h) (reset : hamming a b ≤ ε)
    (within : hamming b c ≤ 9*h) : hamming a c ≤ 19*h := by
  linarith only [hh,le,reset,within,hamming_tri a b c]

theorem edgeBound (a b c d g : Perm α) {ε U : ℝ}
    (tri : hamming (a*g) b ≤ ε)
    (ha : hamming a c ≤ U) (hb : hamming b d ≤ U) :
    hamming g (c⁻¹*d) ≤ ε + 2*U := by
  have i := ratioDistance a b c d
  have j : hamming g (a⁻¹*b) = hamming (a*g) b := by
    rw [← hamming_left a g, mul_inv_cancel_left]
  linarith only [i,ha,hb,tri,j,hamming_tri g (a⁻¹*b) (c⁻¹*d)]

/-- One triangle pair propagates a transition without commutativity. -/
theorem edgeTransport {x y z w r : Perm α} {ε : ℝ}
    (hx : hamming (x*r) z ≤ ε) (hy : hamming (y*r) w ≤ ε) :
    hamming (x*y⁻¹) (z*w⁻¹) ≤ 2*ε := by
  have t := productDistance (x*r) (y*r)⁻¹ z w⁻¹
  rw [inverseDistance, show x*r*(y*r)⁻¹=x*y⁻¹ by group] at t
  linarith only [hx,hy,t]

/-- The four transports along the actual slot. -/
theorem rowStep {a prev b d a' b' d' x : Perm α} {ε : ℝ}
    (hab : hamming a' prev ≤ 10*ε)
    (hsrc : hamming b' b ≤ 10*ε) (hdst : hamming d' d ≤ 10*ε)
    (hac : hamming (a*b') (a'*d') ≤ 10*ε)
    (letter : hamming (d*b⁻¹) x ≤ ε) :
    hamming a (prev*x) ≤ 41*ε := by
  have i := hamming_tri (a*b) (a*b') (a'*d')
  rw [hamming_left, hamming_symm b b'] at i
  have j := hamming_tri (a*b) (a'*d') (prev*d)
  have r : hamming (a*b) (prev*d) = hamming a (prev*(d*b⁻¹)) := by
    rw [← hamming_right b a (prev*(d*b⁻¹))]
    simp [mul_assoc]
  rw [r] at j
  have t := hamming_tri a (prev*(d*b⁻¹)) (prev*x)
  rw [hamming_left] at t
  linarith only [hab,hsrc,hdst,hac,letter,i,j,productDistance a' d' prev d,t]

theorem segment {n : ℕ} (a b : ℕ → Perm α) {h : ℝ}
    (start : a 0 = b 0)
    (step : ∀ j, j < n → hamming (a (j+1)) (b (j+1)) ≤ hamming (a j) (b j) + h) :
    hamming (a n) (b n) ≤ n*h := by
  induction n with
  | zero => simp [start,hamming_self]
  | succ n ih =>
    have h₁ := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (step _ (Nat.lt_succ_self n)).trans (add_le_add_left h₁ h)

/-- Reconstructed edge is independent of the chosen common color. -/
theorem sameEdge {a b c d : G} (h : a*b⁻¹ = c*d⁻¹) : a⁻¹*c=b⁻¹*d := by
  calc
    _ = a⁻¹*(c*d⁻¹)*d := by group
    _ = _ := by rw [← h]; group

omit [Nonempty α] in
/-- Retaining one root spoke transports exactly its transition error. -/
theorem spoke (a b t : Perm α) : hamming a (t*b) = hamming (a*b⁻¹) t := by
  rw [← hamming_right b (a*b⁻¹)]
  simp

/-- Checkpoint control without an input-length factor. -/
theorem centralWindow (root x a b c d e f : Perm α) {ε h : ℝ}
    (step : ε ≤ h) (left : hamming root a ≤ 5*h)
    (right : hamming b x ≤ 5*h)
    (ht : hamming (c⁻¹*d) ((a⁻¹*b)*(e⁻¹*f)) ≤ ε)
    (hc : hamming c a ≤ 2*h) (hd : hamming d b ≤ 2*h)
    (he : hamming e a ≤ 2*h) (hf : hamming f b ≤ 2*h) :
    hamming root x ≤ 19*h :=
  prefixBound _ _ _ _ step left (checkpointBound a b c d e f ht hc hd he hf) right

/-- Given a traversal of an unfolded disk by triangle rewrites, the cost
    of its holonomy is at most the number of steps times the face error. -/
theorem rewriteBudget {n : ℕ} (h : ℕ → Perm α) {ε : ℝ}
    (last : h n = 1) (step : ∀ i, i < n → hamming (h i) (h (i+1)) ≤ ε) :
    move (h 0) ≤ n*ε := by
  have t := segment (n:=n) (fun _ => h 0) h (h:=ε) rfl (fun i hi =>
    (hamming_tri (h 0) (h i) (h (i+1))).trans (add_le_add_right (step i hi) _))
  simpa [last, move] using t

/-- Changing a path of length m costs at most m times its edge budget. -/
theorem pathCost (xs : List (Perm α × Perm α)) {ε : ℝ}
    (h : ∀ x ∈ xs, hamming x.1 x.2 ≤ ε) :
    hamming (xs.map Prod.fst).prod (xs.map Prod.snd).prod ≤ xs.length*ε := by
  induction xs with
  | nil => simp [hamming_self]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm]
    exact (productDistance _ _ _ _).trans
      (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))

theorem diskBudget {L K ε e n : ℝ}
    (he : 0 ≤ ε) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hold : e ≤ (41+2*L*(41+K))* (58*ε)) (hnew : n ≤ 58*ε+11*e) :
    max e n ≤ 58*(1+11*(41+2*L*(41+K)))*ε := by
  have hh : 0 ≤ (41+2*L*(41+K))*(58*ε) := by positivity
  exact max_le (by linarith only [he,hh,hold]) (by linarith only [hold,hnew])

/-- Numeric clearance for nonincident collars, in ninths. -/
theorem collarGap {p o : ℕ} (hp : p ≤ 45) (ho : o ≤ 576) :
    9*p+o < 9*114 := by omega

theorem collarBudget {p o m : ℕ} (hp : p ≤ 45) (ho : o ≤ 576) (hm : m ≤ 6) :
    9*p+o+m*(9*228) < 9*1796 := by omega

/-- Owner pad reused at amplitude 1/3. -/
theorem ownerExact {p : ℕ} (low : 36 ≤ p) (high : p ≤ 54) :
    3*(228-p) ≤ 662 ∧ 9*p + 3*(3*(228-p)) = 9*228 := by omega


open Switch.OneRelation Switch.Seed Switch.Presentation Switch.Fragment
open Switch.Repair Switch.StableGap Switch.Reduction PresentedGroup
variable {X : Type} (U : Set (FreeGroup X)) (u : FreeGroup X)
variable [DecidableEq G] {F : Finset G} (J : Type)

/-- Only the one word at issue needs the order dichotomy. -/
theorem markerIff (hs : Good (laws F))
    (hu : mk U u ≠ 1 → ¬IsOfFinOrder (mk U u)) :
    (of (Letter.x none) : Output (add U u) (laws F) true J) = 1 ↔ mk U u = 1 := by
  constructor
  · intro h
    by_contra hne
    exact survives (good_mix (add_good U u (hu hne)) hs) h
  · exact killed_output U u F J

theorem isoIff (hs : Good (laws F))
    (hu : mk U u ≠ 1 → ¬IsOfFinOrder (mk U u)) :
    Nonempty (Output (add U u) (laws F) true J ≃* Output (add U u) (laws F) false J)
      ↔ mk U u = 1 :=
  iso_iff_killed.trans (markerIff U u J hs hu)

theorem soficIff (hs : Good (laws F))
    (hu : mk U u ≠ 1 → ¬IsOfFinOrder (mk U u))
    {δ : ℝ} (hd : 0 < δ) (obs : Obstruction (laws F) δ) :
    Sofic (Output (add U u) (laws F) true J) ↔ mk U u = 1 := by
  constructor
  · intro hs'
    by_contra hne
    exact output_nonsofic F J hd obs (add_good U u (hu hne)) hs hs'
  · exact fun h => free_case (killed_output U u F J h)

theorem noHardSection {Z : Type} (hs : Good (laws F))
    (hu : ¬IsOfFinOrder (mk U u))
    (p : FreeGroup Z →* Output (add U u) (laws F) true J)
    (s : Output (add U u) (laws F) true J →* FreeGroup Z)
    (right : ∀ a, p (s a) = a) : False := by
  apply noSection (of (Letter.x none)) (survives (good_mix (add_good U u hu) hs)) _ p s right
  intro T _ ρ
  let V := valid_canonical (J:=J) (mix (add U u) (laws F)) true
  exact (Higman.finite_image ρ V.ab V.bc V.cd V.da).1

end Switch.Contractible
