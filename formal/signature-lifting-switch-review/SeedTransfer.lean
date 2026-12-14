import Contractible

/-! Quantitative transfer from the Sandhu–Thom finite inequality.
The inequality, the index counts, and a model for the words are inputs.
No hyperbolic geometry or rank inequality is asserted unconditionally.
-/
noncomputable section
namespace Switch.SeedTransfer
open Switch.Amplify Switch.Repair Switch.Seed Switch.Fragment Switch.OneRelation
open Equiv PresentedGroup

def δ : ℝ := 1 / 10^36
def q : ℝ := 9 * 10^22 + 1
def r : ℝ := 10^6
def s : ℝ := (q-1)/10

theorem tolerances : 0 < δ ∧ δ < 1 := by norm_num [δ]

variable {E T I K : Type}
def tri (t : E × E × E) : FreeGroup E :=
  FreeGroup.of t.1 * FreeGroup.of t.2.1 * (FreeGroup.of t.2.2)⁻¹
def rect (u : E × E × E × E) : FreeGroup E :=
  FreeGroup.of u.1 * (FreeGroup.of u.2.1)⁻¹ *
    FreeGroup.of u.2.2.1 * (FreeGroup.of u.2.2.2)⁻¹

variable (t : T → E × E × E) (u : I → K → E × E × E × E)

def marked : Set (FreeGroup (E ⊕ I × K)) :=
  Set.range (fun a => liftWord Sum.inl (tri (t a))) ∪
    Set.range (fun b : I × K =>
      liftWord Sum.inl (rect (u b.1 b.2)) * (FreeGroup.of (Sum.inr b))⁻¹)

theorem finiteMarked [Finite T] [Finite I] [Finite K] : (marked t u).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem goodMarked {G : Type} [Group G] (f : E → G)
    (edge : ∀ e, ¬ IsOfFinOrder (f e))
    (flat : ∀ a, FreeGroup.lift f (tri (t a)) = 1)
    (nontriv : ∀ i k, ¬ IsOfFinOrder (FreeGroup.lift f (rect (u i k)))) :
    Good (marked t u) := by
  let g : E ⊕ I × K → G := Sum.elim f (fun b => FreeGroup.lift f (rect (u b.1 b.2)))
  have ok : ∀ w ∈ marked t u, FreeGroup.lift g w = 1 := by
    rintro _ (⟨a,rfl⟩ | ⟨b,rfl⟩)
    · rw [eval_lift]; exact flat a
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, eval_lift]; exact mul_inv_cancel _
  intro i
  apply pull_infinite (toGroup ok)
  rw [toGroup.of]
  cases i with
  | inl e => exact edge e
  | inr b => exact nontriv b.1 b.2

variable [Fintype T] [Fintype I] [Fintype K]

/-- Equation (11) with the rectangle average spelled out. No gauge constraint. -/
def estimate : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] (p : E → Perm A),
    q^5/5 ≤ (∑ a, move (FreeGroup.lift p (tri (t a)))) +
      r^2/8 * ∑ i, ((∑ k, (1 - move (FreeGroup.lift p (rect (u i k))))) /
        (Fintype.card K : ℝ))

variable [Nonempty K]
variable (ct : (Fintype.card T : ℝ) = r^2 * ((q-1)*q^5-s^5))
variable (ci : (Fintype.card I : ℝ) = s^5)
variable (rankBound : estimate t u)
include ct ci rankBound

theorem impossible {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (p : E → Perm A)
    (faces : ∀ a, move (FreeGroup.lift p (tri (t a))) < δ)
    (boxes : ∀ i k, 1 - move (FreeGroup.lift p (rect (u i k))) < 4 * δ) : False := by
  have hT : (∑ a, move (FreeGroup.lift p (tri (t a)))) ≤ (Fintype.card T : ℝ) * δ := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun a _ => (faces a).le)
  have hi (i : I) :
      (∑ k, (1 - move (FreeGroup.lift p (rect (u i k))))) / (Fintype.card K : ℝ)
        ≤ 4 * δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm (4*δ)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (boxes i k).le)
  have hI := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hI
  have bad := (rankBound A p).trans
    (add_le_add hT (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ r^2/8)))
  rw [ct,ci] at bad
  norm_num [s,r,q,δ] at bad

theorem markedObstruction : Obstruction (marked t u) δ := by
  intro A fA nA dA p hp
  by_contra! miss
  apply impossible t u ct ci rankBound (p ∘ Sum.inl)
  · intro a
    rw [← eval_lift]
    exact hp _ (Or.inl ⟨a,rfl⟩)
  · intro i k
    have close := hp _ (Or.inr ⟨(i,k),rfl⟩)
    rw [map_mul,map_inv,FreeGroup.lift_apply_of,eval_lift,← hamming_move] at close
    have h := (length_close _ _ close.le).1
    linarith only [h,miss (.inr (i,k)),tolerances.1]

variable {G : Type} [Group G] [DecidableEq G]

/-- For a rectangle x y⁻¹ z w⁻¹ we need the edges, x y⁻¹,
    x y⁻¹ z, and the full rectangular product in the partial table. -/
def covered (F : Finset G) (f : E → G) (b : E × E × E × E) : Prop :=
  let a := f b.1 * (f b.2.1)⁻¹
  let c := a * f b.2.2.1
  a ∈ F ∧ c ∈ F ∧ c * (f b.2.2.2)⁻¹ ∈ F

omit ct ci rankBound [Nonempty K] in
theorem partialProduct (F : Finset G) {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (p : Mark F → Perm A) (hp : ∀ r ∈ laws F, move (FreeGroup.lift p r) < δ)
    (x y z : G) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (eq : x * y = z) :
    hamming (extend F p x * extend F p y) (extend F p z) < δ := by
  subst z
  have h := hp _ ⟨(x,y),⟨hx,hy,hz⟩,rfl⟩
  rw [hamming_move]
  simpa only [relation,map_mul,map_inv,ext_word] using h

omit ct ci rankBound [Nonempty K] in
theorem threeProducts {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (x y z w a b c : Perm A)
    (h₁ : hamming (a*y) x < δ)
    (h₂ : hamming (a*z) b < δ)
    (h₃ : hamming (c*w) b < δ)
    (h₄ : 1 - move c < δ) : 1 - move (x*y⁻¹*z*w⁻¹) < 4*δ := by
  have e₁ : hamming (x*y⁻¹*z*w⁻¹) (a*z*w⁻¹) < δ := by
    rw [hamming_right,hamming_right,← hamming_right y,inv_mul_cancel_right,hamming_symm]
    exact h₁
  have e₂ : hamming (a*z*w⁻¹) (b*w⁻¹) < δ := by rwa [hamming_right]
  have e₃ : hamming (b*w⁻¹) c < δ := by
    rw [← hamming_right w,inv_mul_cancel_right,hamming_symm]; exact h₃
  have e : hamming (x*y⁻¹*z*w⁻¹) c ≤ 3*δ := by
    linarith only [e₁,e₂,e₃,hamming_tri (x*y⁻¹*z*w⁻¹) (a*z*w⁻¹) (b*w⁻¹),
      hamming_tri (x*y⁻¹*z*w⁻¹) (b*w⁻¹) c]
  linarith only [h₄,(length_close _ _ e).1]

/-- The table variant uses the full 10⁻³⁶ tolerance. Inverse symbols are
    handled by solving for the last positive factor via right invariance. -/
theorem tableObstruction (F : Finset G) (f : E → G)
    (edge : ∀ e, f e ∈ F)
    (flat : ∀ a, FreeGroup.lift f (tri (t a)) = 1)
    (nontriv : ∀ i k, FreeGroup.lift f (rect (u i k)) ≠ 1)
    (cover : ∀ i k, covered F f (u i k)) :
    Obstruction (laws F) δ := by
  intro A fA nA dA p hp
  by_contra! miss
  apply impossible t u ct ci rankBound (extend F p ∘ f)
  · intro a
    have eq := flat a
    simp only [tri,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one] at eq
    simp only [tri,map_mul,map_inv,FreeGroup.lift_apply_of,Function.comp_apply,← hamming_move]
    exact partialProduct F p hp _ _ _ (edge _) (edge _) (edge _) eq
  · intro i k
    let d := u i k
    let a := f d.1 * (f d.2.1)⁻¹
    let b := a * f d.2.2.1
    let c := b * (f d.2.2.2)⁻¹
    obtain ⟨ha,hb,hc⟩ := cover i k
    have ne : c ≠ 1 := by
      simpa only [rect,map_mul,map_inv,FreeGroup.lift_apply_of] using nontriv i k
    have low : 1 - move (extend F p c) < δ := by
      rw [extend,dif_pos (show c ∈ F ∧ c ≠ 1 from ⟨hc,ne⟩)]
      exact miss _
    simp only [rect,map_mul,map_inv,FreeGroup.lift_apply_of,Function.comp_apply]
    exact threeProducts _ _ _ _ (extend F p a) (extend F p b) (extend F p c)
      (partialProduct F p hp _ _ _ ha (edge _) (edge _) (inv_mul_cancel_right _ _))
      (partialProduct F p hp _ _ _ ha (edge _) hb rfl)
      (partialProduct F p hp _ _ _ hc (edge _) hb (inv_mul_cancel_right _ _)) low

variable [Fintype E]

def prefixes (f : E → G) (b : E × E × E × E) : Finset G :=
  let a := f b.1 * (f b.2.1)⁻¹
  let c := a * f b.2.2.1
  {a,c,c * (f b.2.2.2)⁻¹}

def fragment (f : E → G) : Finset G :=
  insert 1 ((Finset.univ.image f) ∪
    (Finset.univ : Finset (I × K)).biUnion (fun b => prefixes f (u b.1 b.2)))

omit ct ci rankBound [Nonempty K] in
theorem fragmentCovered (f : E → G) (i : I) (k : K) :
    covered (fragment u f) f (u i k) := by
  have h : prefixes f (u i k) ⊆ fragment u f := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(i,k),Finset.mem_univ _,hx⟩))
  exact ⟨h (by simp [prefixes]),h (by simp [prefixes]),h (by simp [prefixes])⟩

/-- This is the seed format directly accepted by HardFamily and HardBridge. -/
theorem fragmentSeed (f : E → G)
    (tf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g)
    (flat : ∀ a, FreeGroup.lift f (tri (t a)) = 1)
    (nontriv : ∀ i k, FreeGroup.lift f (rect (u i k)) ≠ 1) :
    (laws (fragment u f)).Finite ∧ Good (laws (fragment u f)) ∧
    Obstruction (laws (fragment u f)) δ := by
  refine ⟨finite_laws _,good_laws _ tf,tableObstruction t u ct ci rankBound _
    f ?_ flat nontriv (fragmentCovered u f)⟩
  intro e
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem f (Finset.mem_univ e)))

end Switch.SeedTransfer
