import Incidence
import Tagged
import H1Methods.Switch.FreeQuotient

/-!
Assembly of the same-degree quantitative correction theorem.
The certificate contains paths, identities of free words and bounded derivations.
It has no permutation labels, error bounds or desired solution as input.
-/
namespace Switch.Assembly

open Equiv Switch.Incidence Switch.Contractible Switch.Amplify
open Switch.Presentation Switch.Repair Switch.Seed
noncomputable section

variable {V S R T α ι κ J : Type} {j : Bool} {δ ε h : ℝ} {L n : ℕ}

inductive Path (P : Layout V S R) (w : R → FreeGroup T) :
    S → S → FreeGroup T → ℕ → Prop
  | nil (v) : Path P w v v 1 0
  | snoc {u v g k} : Path P w u (P.prev v) g k →
      Path P w u v (g * w (P.row v)) (k+1)

def Cycle (P : Layout V S R) (w : R → FreeGroup T) (L : ℕ) (g : FreeGroup T) :=
  ∃ v k, k ≤ L ∧ Path P w v v g k

inductive Deriv (C : FreeGroup T → Prop) (aux : FreeGroup T) :
    FreeGroup T → ℕ → Prop
  | fixed {g} : C g → Deriv C aux g 1
  | virtual : Deriv C aux aux 0
  | inv {g k} : Deriv C aux g k → Deriv C aux g⁻¹ k
  | conj {g k} (x) : Deriv C aux g k → Deriv C aux (x⁻¹*g*x) k
  | mul {a b k m} : Deriv C aux a k → Deriv C aux b m → Deriv C aux (a*b) (k+m)

variable [Fintype α] [Nonempty α] [DecidableEq α]
variable {P : Layout V S R} {w : R → FreeGroup T} {f : Field V α}

theorem pathBound (X : T → Perm α)
    (s : ∀ i, hamming (out P f i)
      (out P f (P.prev i) * FreeGroup.lift X (w (P.row i))) ≤ h)
    {u v g k} (p : Path P w u v g k) :
    hamming (out P f v) (out P f u * FreeGroup.lift X g) ≤ k*h := by
  induction p with
  | nil => simp [hamming_self]
  | @snoc v g k _ ih =>
    rw [map_mul,← mul_assoc]
    apply (hamming_tri _ (out P f (P.prev v) * FreeGroup.lift X (w (P.row v))) _).trans
    rw [hamming_right]
    exact (add_le_add (s v) ih).trans (by push_cast; linarith)

theorem cycleBound (X : T → Perm α)
    (s : ∀ i, hamming (out P f i)
      (out P f (P.prev i) * FreeGroup.lift X (w (P.row i))) ≤ h)
    (hh : 0 ≤ h) {g} (p : Cycle P w L g) : move (FreeGroup.lift X g) ≤ L*h := by
  obtain ⟨v,k,hk,q⟩ := p
  have t := pathBound X s q
  rw [hamming_symm,show hamming (out P f v * FreeGroup.lift X g) (out P f v) =
    move (FreeGroup.lift X g) by simpa [move] using hamming_left (out P f v) (FreeGroup.lift X g) 1] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh)

theorem derivBound (X : T → Perm α) {C : FreeGroup T → Prop} {a g k}
    (one : FreeGroup.lift X a = 1)
    (small : ∀ g, C g → move (FreeGroup.lift X g) ≤ h)
    (proof : Deriv C a g k) : move (FreeGroup.lift X g) ≤ k*h := by
  induction proof with
  | fixed cg => simpa using small _ cg
  | virtual => simp [one,move,hamming_self]
  | @inv g k _ ih =>
    rw [map_inv,show move (FreeGroup.lift X g)⁻¹ = move (FreeGroup.lift X g) by
      simpa [move] using inverseDistance (FreeGroup.lift X g) 1]
    exact ih
  | conj x _ ih => rw [map_mul,map_mul,map_inv,move_conj]; exact ih
  | @mul a b k m _ _ iha ihb =>
    rw [map_mul,Nat.cast_add,add_mul]
    have t := productDistance (FreeGroup.lift X a) (FreeGroup.lift X b) 1 1
    rw [one_mul] at t
    exact t.trans (add_le_add iha ihb)

def Trail (next : S → S) (a b : S) (k : ℕ) : Prop :=
  ∃ p : ℕ → S, p 0 = a ∧ p k = b ∧ ∀ i, i < k → next (p (i+1)) = p i

theorem trailBound {next : S → S} {a b k} (E : S → ℝ)
    (s : ∀ i, E i ≤ E (next i) + h) (p : Trail next a b k) :
    E b ≤ E a + k*h := by
  obtain ⟨p,rfl,rfl,hp⟩ := p
  induction k with
  | zero => simp
  | succ k ih =>
    have t := s (p (k+1))
    rw [hp k (by omega)] at t
    push_cast
    linarith [ih (fun i hi => hp i (by omega))]

theorem window (a : ℕ → Perm α) (hh : 0 ≤ h) (he : 0 ≤ ε) (le : ε ≤ h)
    (s : ∀ i, i < 10*n+9 → hamming (a i) (a (i+1)) ≤ h)
    (check : ∀ j, 0 < j → j ≤ n → move (Tagged.probe a j) ≤ ε)
    {i : ℕ} (hi : i ≤ 10*n+9) : hamming (a 0) (a i) ≤ 19*h := by
  have forward (u k : ℕ) (hk : u+k ≤ 10*n+9) :
      hamming (a u) (a (u+k)) ≤ k*h :=
    segment (n:=k) (fun _ => a u) (fun t => a (u+t)) rfl
      (fun t ht => (hamming_tri _ (a (u+t)) _).trans
        (add_le_add_right (s (u+t) (by omega)) _))
  have within (u v r : ℕ) (hu : u ≤ 10*n+9) (hv : v ≤ 10*n+9)
      (uv : u ≤ v+r) (vu : v ≤ u+r) : hamming (a u) (a v) ≤ r*h := by
    rcases le_total u v with l | l
    · have t := forward u (v-u) (by omega)
      rw [Nat.add_sub_of_le l] at t
      exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show v-u ≤ r by omega)) hh)
    · have t := forward v (u-v) (by omega)
      rw [Nat.add_sub_of_le l,hamming_symm] at t
      exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show u-v ≤ r by omega)) hh)
  obtain ⟨j,hj,l,r⟩ := Tagged.coverage hi
  have test : hamming (Tagged.ratio a 7 j) (Tagged.ratio a 5 j * Tagged.ratio a 3 j) ≤ ε := by
    by_cases pos : 0 < j
    · simpa only [Tagged.probe,mul_assoc,moveRatio] using check j pos hj
    · have : j = 0 := by omega
      simp [this,Tagged.ratio,hamming_self,he]
  apply centralWindow (a 0) (a i) (a 5) (a (5+10*j)) (a 7)
    (a (7+10*j)) (a 3) (a (3+10*j)) le
  · exact_mod_cast within 0 5 5 (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast within (5+10*j) i 5 (by omega) hi l r
  · exact test
  · exact_mod_cast within 7 5 2 (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast within (7+10*j) (5+10*j) 2 (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast within 3 5 2 (by omega) (by omega) (by omega) (by omega)
  · exact_mod_cast within (3+10*j) (5+10*j) 2 (by omega) (by omega) (by omega) (by omega)


local notation "Lt" => Letter (ι ⊕ κ) J
local notation "Ft" => FreeGroup (Option (ι ⊕ κ) ⊕ J)

def virtualLaw (j : Bool) : FreeGroup Lt :=
  if j then FreeGroup.of Letter.w * (FreeGroup.of Letter.z)⁻¹ else 1

structure Plan (P : Layout V S R) (K : Set (FreeGroup κ)) (j : Bool) (ι J : Type)
    (L n : ℕ) where
  word : R → FreeGroup (Letter (ι ⊕ κ) J)
  signed : ∀ r, ∃ x, word r = FreeGroup.of x ∨ word r = (FreeGroup.of x)⁻¹
  rep : Letter (ι ⊕ κ) J → R
  spare : j = true → rep Letter.w = rep Letter.z
  derive : ∀ g ∈ rels (mix (∅ : Set (FreeGroup (Option ι))) K) j J,
    ∃ k, k ≤ L+1 ∧ Deriv (Cycle P word L) (virtualLaw j) g k
  root : S → S
  pot : S → FreeGroup (Option (ι ⊕ κ) ⊕ J)
  steady : ∀ i, root (P.prev i) = root i
  origin : ∀ i, pot (root i) = 1 ∧ root (root i) = root i
  advance : ∀ i, pot i = pot (P.prev i) * FreeGroup.lift (forget j) (word (P.row i))
  raw : ℕ → S
  trace : ∀ t, t < 10*n+9 → P.prev (raw (t+1)) = raw t
  killed : ∀ t, t ≤ 10*n+9 → root (raw t) = raw 0 ∧ pot (raw t) = 1
  reset : S → Prop
  restart : ∀ i, reset i → pot i = 1
  cover : ∀ i, (∃ k, k ≤ L ∧ Trail P.prev (root i) i k) ∨
    (∃ t, t ≤ 10*n+9 ∧ i = raw t) ∨
    (∃ u k, reset u ∧ k ≤ 9 ∧ Trail P.prev u i k)

variable {K : Set (FreeGroup κ)} (D : Plan P K j ι J L n)

def read (f : Field V α) (x : Lt) := observed P f (D.rep x)
def Xrow (f : Field V α) (r : R) := FreeGroup.lift (read D f) (D.word r)
def Yrow (f : Field V α) (r : R) := FreeGroup.lift (correct j (read D f)) (D.word r)
def Zslot (f : Field V α) (i : S) :=
  out P f (D.root i) * FreeGroup.lift (read D f ∘ keep) (D.pot i)
def corrected (f : Field V α) := repair P f (Yrow D f) (Zslot D f)

structure Checks (f : Field V α) (ε : ℝ) : Prop where
  face : Faces P.toShape f ε
  compare : ∀ r, move (observed P f r * (Xrow D f r)⁻¹) ≤ ε
  probes : ∀ j, 0 < j → j ≤ n → move (Tagged.probe (out P f ∘ D.raw) j) ≤ ε
  resets : ∀ i, D.reset i → move ((out P f (D.root i))⁻¹ * out P f i) ≤ ε

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem sequenceExact (i : S) :
    Zslot D f i = Zslot D f (P.prev i) * Yrow D f (P.row i) := by
  have eq : (FreeGroup.lift (read D f ∘ keep)).comp
      (FreeGroup.lift (forget j)) = FreeGroup.lift (correct j (read D f)) := by
    apply FreeGroup.ext_hom
    intro t
    cases t <;> cases j <;> simp [forget,keep,correct]
  unfold Zslot Yrow
  rw [D.steady,D.advance i,map_mul,← MonoidHom.comp_apply,eq,mul_assoc]

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem exactResult (f : Field V α) : Flat P.toShape (corrected D f) :=
  flatRepair P f _ _ (sequenceExact D)

def budget (L : ℕ) (ε : ℝ) := 41 * L * ((L:ℝ)+1) * ε
def factorCost (L : ℕ) (δ : ℝ) := 41 + 41 * L * ((L:ℝ)+1) * rate δ
def guarantee (L : ℕ) (δ : ℝ) := 41 + 2 * L * factorCost L δ

theorem nearFromCycles (he : 0 ≤ ε) (checks : Checks D f ε) :
    Near (∅ : Set (FreeGroup (Option ι))) K j (read D f) (budget L ε) := by
  have c (r : R) : hamming (observed P f r) (Xrow D f r) ≤ ε := by
    rw [hamming_move]; exact checks.compare r
  have s := Incidence.step P checks.face he _ c
  have obs : FreeGroup.lift (read D f) (virtualLaw (ι:=ι) (κ:=κ) (J:=J) j) = 1 := by
    unfold virtualLaw
    split
    · rename_i q; simp [read,D.spare q]
    · simp
  intro g hg
  obtain ⟨k,hk,d⟩ := D.derive g hg
  have t := derivBound (read D f) obs (fun _ cyc =>
    cycleBound (read D f) s (by positivity) cyc) d
  apply t.trans
  calc
    _ ≤ ((L:ℝ)+1) * (L*(41*ε)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = budget L ε := by unfold budget; ring

theorem motion (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 ≤ ε) (checks : Checks D f ε) (r : R) :
    hamming (Xrow D f r) (Yrow D f r) ≤ rate δ * budget L ε := by
  obtain ⟨_,cost⟩ := linear_repair obs hd hd' (by unfold budget; positivity)
    (nearFromCycles D he checks)
  obtain ⟨x,hx|hx⟩ := D.signed r
  · simpa [Xrow,Yrow,hx] using cost x
  · simpa [Xrow,Yrow,hx,inverseDistance] using cost x


theorem ratePositive (hd : 0 < δ) (hd' : δ < 1) : 0 ≤ rate δ := by
  have z : 0 ≤ 1 - Real.log δ := by linarith [Real.log_nonpos hd.le hd'.le]
  unfold rate
  positivity

theorem stepCost (hd : 0 < δ) (hd' : δ < 1) (he : 0 ≤ ε) :
    ε ≤ factorCost L δ * ε := by
  have t := ratePositive hd hd'
  unfold factorCost
  rw [add_mul]
  linarith [show 0 ≤ 41 * (L:ℝ) * ((L:ℝ)+1) * rate δ * ε by positivity]

theorem along (he : 0 ≤ ε) (checks : Checks D f ε)
    (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1) (i : S) :
    hamming (out P f i) (out P f (P.prev i) * Yrow D f (P.row i)) ≤ factorCost L δ * ε := by
  have c (r : R) : hamming (observed P f r) (Xrow D f r) ≤ ε := by
    rw [hamming_move]; exact checks.compare r
  have s := Incidence.step P checks.face he _ c i
  apply (hamming_tri _ (out P f (P.prev i) * Xrow D f (P.row i)) _).trans
  rw [hamming_left]
  apply (add_le_add s (motion D obs hd hd' he checks _)).trans
  unfold factorCost budget
  exact le_of_eq (by ring)

theorem slotBound (he : 0 ≤ ε) (checks : Checks D f ε)
    (le : ε ≤ h) (hl : 19 ≤ L)
    (s : ∀ i, hamming (out P f i) (out P f (P.prev i) * Yrow D f (P.row i)) ≤ h)
    (i : S) : hamming (out P f i) (Zslot D f i) ≤ L*h := by
  let E := fun t => hamming (out P f t) (Zslot D f t)
  have hh := he.trans le
  have s' (v : S) : E v ≤ E (P.prev v) + h := by
    unfold E
    rw [sequenceExact D (f:=f) v]
    apply (hamming_tri _ (out P f (P.prev v) * Yrow D f (P.row v)) _).trans
    rw [hamming_right,add_comm]
    exact add_le_add_right (s v) _
  have l19 : (19:ℝ) ≤ L := by exact_mod_cast hl
  have slack : 19*h ≤ L*h := mul_le_mul_of_nonneg_right l19 hh
  rcases D.cover i with ⟨k,hk,p⟩|⟨t,ht,rfl⟩|⟨u,k,hu,hk,p⟩
  · apply (trailBound E s' p).trans
    have z : E (D.root i) = 0 := by
      simp [E,Zslot,(D.origin i).1,(D.origin i).2,hamming_self]
    rw [z,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh
  · have const (t) (ht : t ≤ 10*n+9) : Zslot D f (D.raw t) = out P f (D.raw 0) := by
      simp [Zslot,(D.killed t ht).1,(D.killed t ht).2]
    have st (u) (h₁ : u < 10*n+9) :
        hamming (out P f (D.raw u)) (out P f (D.raw (u+1))) ≤ h := by
      have z := sequenceExact D (f:=f) (D.raw (u+1))
      rw [D.trace _ h₁,const _ h₁,const _ h₁.le] at z
      have o := (mul_left_cancel ((mul_one (out P f (D.raw 0))).trans z)).symm
      have a := s (D.raw (u+1))
      rwa [D.trace _ h₁,o,mul_one,hamming_symm] at a
    rw [const _ ht,hamming_symm]
    exact (window (out P f ∘ D.raw) hh he le st checks.probes ht).trans slack
  · apply (trailBound E s' p).trans
    have reset : E u ≤ ε := by
      have z := checks.resets u hu
      rw [moveRatio,hamming_symm] at z
      simpa [E,Zslot,D.restart _ hu] using z
    have k9 : (k:ℝ) ≤ 9 := by exact_mod_cast hk
    exact (add_le_add reset (mul_le_mul_of_nonneg_right k9 hh)).trans
      ((show ε + 9*h ≤ 19*h by linarith).trans slack)

/-- Uniform same-degree repair from the actual face and probe readings.
    All word lengths, degrees and error values are universally quantified. -/
theorem uniformRepair (obs : Obstruction K δ) (hd : 0 < δ) (hd' : δ < 1)
    (hl : 19 ≤ L) (he : 0 ≤ ε) (checks : Checks D f ε) :
    Flat P.toShape (corrected D f) ∧
    Close P.toShape f (corrected D f) (guarantee L δ * ε) := by
  refine ⟨exactResult D f,?_⟩
  have le := stepCost (L:=L) hd hd' he
  have hh := he.trans le
  have large : factorCost L δ * ε ≤ L * (factorCost L δ * ε) :=
    le_mul_of_one_le_left hh (by exact_mod_cast (show 1 ≤ L by omega))
  have bc (r) : hamming (dest P f r) (Yrow D f r * base P f r) ≤ factorCost L δ * ε := by
    rw [spoke]
    have cp : hamming (observed P f r) (Xrow D f r) ≤ ε := by
      rw [hamming_move]; exact checks.compare r
    apply (hamming_tri (observed P f r) (Xrow D f r) _).trans
    apply (add_le_add cp (motion D obs hd hd' he checks r)).trans
    unfold factorCost budget
    linarith
  rw [show guarantee L δ * ε = 41*ε + 2*(L*(factorCost L δ * ε)) by unfold guarantee; ring]
  exact closeRepair P f _ _ he le large checks.face bc
    (slotBound D he checks le hl (along D he checks obs hd hd'))

end
end Switch.Assembly
