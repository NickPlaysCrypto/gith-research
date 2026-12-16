import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Star.Real


/- A polynomial diagonal scaling certificate for the three-round star operators.
All arithmetic used to certify a scaling is integer arithmetic. -/
namespace ErasureStar
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

structure Star where
  k : ℤ
  b : ℤ
  d : Four ℤ
  c : ℤ

def Star.ds (s : Star) (r a : Bool) : ℤ :=
  if r = a then s.d.a + s.d.b else s.d.c + s.d.d
def Star.dx (s : Star) (r a : Bool) : ℤ :=
  if r = a then s.d.a - s.d.b else s.d.c - s.d.d

structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Poly.eval (p : Poly) (u v : ℝ) : ℝ :=
  p.a*u^5 + p.b*u^4*v + p.c*u^3*v^2 + p.d*u^2*v^3 + p.e*u*v^4 + p.f*v^5

def Poly.good (p : Poly) : Bool :=
  decide (0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ 0 < p.f)

theorem Poly.pos {p : Poly} (h : p.good = true) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (unit : u^2+v^2=1) : 0 < p.eval u v := by
  simp only [good, decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  unfold eval
  rcases lt_or_eq_of_le hu with hp|hp
  · positivity
  · have hpv : 0 < v := by nlinarith
    positivity

def residual (w l f : Poly) (h m p : ℤ) : Poly :=
  ⟨h*w.a-m*l.a-p*f.a,h*w.b-m*l.b-p*f.b,h*w.c-m*l.c-p*f.c,
   h*w.d-m*l.d-p*f.d,h*w.e-m*l.e-p*f.e,h*w.f-m*l.f-p*f.f⟩

theorem res_eval (w l f : Poly) (h m p : ℤ) (u v : ℝ) :
    (residual w l f h m p).eval u v =
    h*w.eval u v - m*l.eval u v - p*f.eval u v := by
  unfold Poly.eval residual
  push_cast
  ring

def valid (w l f x : Poly) (h j m p y : ℤ) : Bool :=
  let a := residual w l f h m p
  let b := residual w l f j m p
  w.good && decide (0 ≤ a.a ∧ y*x.a ≤ a.b ∧ y*x.b ≤ a.c + b.a ∧
    y*x.c ≤ a.d + b.b ∧ y*x.d ≤ a.e + b.c ∧ y*x.e ≤ a.f + b.d ∧
    y*x.f ≤ b.e ∧ 0 ≤ b.f)

theorem row_poly (w l f x : Poly) (h j m p y : ℤ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (unit : u^2+v^2=1) (H : valid w l f x h j m p y = true) :
    0 < w.eval u v ∧
    (m:ℝ)*l.eval u v + p*f.eval u v + y*u*v*x.eval u v ≤
    ((h:ℝ)*u^2+j*v^2)*w.eval u v := by
  let a := residual w l f h m p
  let b := residual w l f j m p
  unfold valid at H
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  refine ⟨Poly.pos H.1 hu hv unit, ?_⟩
  have ri : (y:ℝ)*u*v*x.eval u v ≤ u^2*a.eval u v+v^2*b.eval u v := by
    have hs : (0:ℝ) ≤ a.a ∧ (y:ℝ)*x.a ≤ a.b ∧ (y:ℝ)*x.b ≤ a.c + (b.a:ℝ) ∧
      (y:ℝ)*x.c ≤ a.d + (b.b:ℝ) ∧ (y:ℝ)*x.d ≤ a.e + (b.c:ℝ) ∧
      (y:ℝ)*x.e ≤ a.f + (b.d:ℝ) ∧ (y:ℝ)*x.f ≤ b.e ∧ (0:ℝ) ≤ b.f := by
        exact_mod_cast H.2
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hs
    unfold Poly.eval
    linear_combination u^7*h0 + u^6*v*h1 + u^5*v^2*h2 + u^4*v^3*h3 +
      u^3*v^4*h4 + u^2*v^5*h5 + u*v^6*h6 + v^7*h7
  unfold a b at ri
  rw [res_eval, res_eval] at ri
  linear_combination ri - ((m:ℝ)*l.eval u v+p*f.eval u v)*unit


def get (L : List Poly) (n : ℕ) (r a : Bool) (j : ℕ) : Poly :=
  L[(2*r.toNat+a.toNat)*(n+1)+j]?.getD ⟨0,0,0,0,0,0⟩

def count (n : ℕ) (r : Bool) (j : ℕ) : ℕ := if r then j else n-j
def next (r : Bool) (j : ℕ) : ℕ := if r then j-1 else j+1
def sg (r : Bool) : ℤ := if r then -1 else 1

def row (n : ℕ) (s : Star) (L : List Poly) (r a : Bool) (j : ℕ) : Bool :=
  let t := (count n r j : ℤ)
  let k := (4 - (n:ℤ))
  let z := s.c - s.ds r a - s.b*(2*t - n)
  let b := s.b*k*sg r
  valid (get L n r a j) (get L n (!r) a (next r j)) (get L n (!r) (!a) j)
    (get L n (!r) a j) (z-b) (z+b) (2*s.k*t) |s.dx r a| (2*s.k*k)

def check (n : ℕ) (s : Star) (L : List Poly) : Bool :=
  decide (n ≤ 4 ∧ 0 ≤ s.k) &&
    [false,true].all fun r => [false,true].all fun a =>
      (List.range (n+1)).all (row n s L r a)

def Certified (n : ℕ) (s : Star) : Prop := ∃ L, check n s L = true


/-- Register order R, optional spectator A, and n individual live qubits.
When the test ignores A, its amplitudes still range over both values. -/
abbrev Wire (n : ℕ) := Bool × Bool × (Fin n → Bool)
variable {n : ℕ}
def rf (i : Wire n) : Wire n := (!i.1,i.2)
def af (i : Wire n) : Wire n := (!i.1,!i.2.1,i.2.2)
def bf (j : Fin n) (i : Wire n) : Wire n :=
  (!i.1,i.2.1,fun t => if t = j then !i.2.2 t else i.2.2 t)
theorem rf_inv : Function.Involutive (rf (n:=n)) := by intro i; simp [rf]
theorem af_inv : Function.Involutive (af (n:=n)) := by intro i; simp [af]
theorem bf_inv (j : Fin n) : Function.Involutive (bf j) := by
  intro i
  simp [bf]
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext t
  by_cases h : t = j <;> simp [h]

def ones (i : Wire n) : ℕ := ∑ j : Fin n, (i.2.2 j).toNat
theorem ones_le (i : Wire n) : ones i ≤ n := by
  have h : ∀ j : Fin n, (i.2.2 j).toNat ≤ 1 := by intro j; cases i.2.2 j <;> decide
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans (by simp)

theorem ones_flip (i : Wire n) (j : Fin n) (h : i.1 = i.2.2 j) :
    ones (bf j i) = next i.1 (ones i) := by
  have hh : ones (bf j i) + (i.2.2 j).toNat = ones i + (!i.2.2 j).toNat := by
    unfold ones
    have aux (x : ℕ) : (∑ t : Fin n, if t=j then x else 0) = x := by simp
    rw [← aux (i.2.2 j).toNat, ← aux (!i.2.2 j).toNat, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = j <;> simp [bf,ht,add_comm]
  rw [← h] at hh
  cases h' : i.1 <;> simp [h',next] at * <;> omega

theorem match_count (i : Wire n) :
    (∑ j : Fin n, if i.1 = i.2.2 j then (1:ℝ) else 0) =
      (count n i.1 (ones i) : ℝ) := by
  have hi := ones_le i
  have he : (ones i : ℝ) = ∑ j : Fin n, ((i.2.2 j).toNat:ℝ) := by
    unfold ones; push_cast; rfl
  cases hh : i.1
  · simp only [count, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hi, he]
    rw [show (n:ℝ) = ∑ _j : Fin n, (1:ℝ) by simp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases i.2.2 j <;> simp
  · simp only [count, ↓reduceIte, he]
    apply Finset.sum_congr rfl
    intro j _
    cases i.2.2 j <;> simp

/-- Weighted two-term square on each involutive edge. -/
theorem edge {ι : Type} [Fintype ι] (g : ι → ι) (ig : Function.Involutive g)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (a : ι → ℝ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (sym : ∀ i, c (g i) = c i) :
    (∑ i, c i * a i * a (g i)) ≤ ∑ i, c i * w (g i) * (a i)^2 / w i := by
  let e : Equiv ι ι := ⟨g,g,ig,ig⟩
  let f (i : ι) := c i * w (g i) * (a i)^2 / w i
  have bound (i : ι) : 2*(c i * a i * a (g i)) ≤ f i + f (g i) := by
    unfold f
    rw [ig i,sym i]
    have ha := hw i
    have hb := hw (g i)
    field_simp
    nlinarith only [mul_nonneg (hc i) (sq_nonneg (w (g i)*a i - w i*a (g i)))]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, show (∑ i, f (g i)) = ∑ i, f i
      from e.sum_comp f] at h
  change _ ≤ ∑ i, f i
  linarith

structure Field where
  u : ℝ
  v : ℝ
  phase : Bool → ℂ
  hu : 0 ≤ u
  hv : 0 ≤ v
  unit : u^2+v^2=1
  small : ∀ r, ‖phase r‖ ≤ 1

def zrow (f : Field) (i : Wire n) : ℝ :=
  2*(count n i.1 (ones i) : ℝ) - n +
    (4-(n:ℝ))*(sg i.1:ℝ)*(f.u^2-f.v^2)

def lateral (f : Field) (n : ℕ) : ℝ := 2*(4-(n:ℝ))*f.u*f.v
def weight (f : Field) (L : List Poly) (i : Wire n) : ℝ :=
  (get L n i.1 i.2.1 (ones i)).eval f.u f.v
def pairCoeff (s : Star) (i : Wire n) : ℝ := |(s.dx i.1 i.2.1:ℝ)|
def liveCoeff (s : Star) (i : Wire n) (j : Fin n) : ℝ :=
  if i.1 = i.2.2 j then 2*(s.k:ℝ) else 0
def budget (s : Star) (f : Field) (i : Wire n) : ℝ :=
  s.c - (s.ds i.1 i.2.1:ℝ) - (s.b:ℝ)*zrow f i

theorem transfer {s : Star} {L : List Poly} (h : check n s L = true)
    (f : Field) (i : Wire n) :
    0 < weight f L i ∧
      (∑ j, liveCoeff s i j * weight f L (bf j i)) +
        pairCoeff s i * weight f L (af i) +
        s.k*lateral f n * weight f L (rf i) ≤ budget s f i * weight f L i := by
  unfold check at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hrow := h.2 i.1 (by cases i.1 <;> simp) i.2.1 (by cases i.2.1 <;> simp)
      (ones i) (List.mem_range.mpr (Nat.lt_succ_of_le (ones_le i)))
  unfold row at hrow
  have t := row_poly _ _ _ _ _ _ _ _ _ f.hu f.hv f.unit hrow
  refine ⟨t.1, ?_⟩
  let new := (get L n (!i.1) i.2.1 (next i.1 (ones i))).eval f.u f.v
  have live : (∑ j, liveCoeff s i j * weight f L (bf j i)) =
      (count n i.1 (ones i):ℝ)*(2*s.k*new) := by
    rw [← match_count, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hh : i.1 = i.2.2 j
    · simp only [liveCoeff, hh, ↓reduceIte, weight, ones_flip i j hh, one_mul]
      rw [← hh]
      rfl
    · simp [liveCoeff,hh]
  rw [live]
  have a := t.2
  push_cast at a
  unfold budget zrow pairCoeff lateral weight new
  simp only [af, rf, show ones (!i.1,!i.2.1,i.2.2) = ones i from rfl,
    show ones (!i.1,i.2) = ones i from rfl]
  have unit := f.unit
  linear_combination a + ((s.c:ℝ) - (s.ds i.1 i.2.1:ℝ) -
    (s.b:ℝ)*(2*(count n i.1 (ones i):ℝ)-n)) * (get L n i.1 i.2.1 (ones i)).eval f.u f.v * unit


def cross (x y : ℂ) : ℝ := (star x * y).re

theorem cross_le (x y : ℂ) : |cross x y| ≤ ‖x‖*‖y‖ := by
  simpa [cross, norm_mul] using Complex.abs_re_le_norm (star x * y)

def spin (ψ : Wire n → ℂ) (f : Field) (i : Wire n) : ℝ :=
  (∑ j : Fin n, if i.1 = i.2.2 j then 2*cross (ψ i) (ψ (bf j i)) else 0) +
    lateral f n * cross (ψ i) (f.phase i.1 * ψ (rf i))

def cell (ψ : Wire n → ℂ) (f : Field) (s : Star) (i : Wire n) : ℝ :=
  s.k*spin ψ f i + s.b*zrow f i*‖ψ i‖^2 +
  (s.ds i.1 i.2.1:ℝ)*‖ψ i‖^2 + (s.dx i.1 i.2.1:ℝ)*cross (ψ i) (ψ (af i))

theorem energy {s : Star} (h : Certified n s) (ψ : Wire n → ℂ) (f : Field) :
    (∑ i, cell ψ f s i) ≤ (s.c:ℝ) * ∑ i, ‖ψ i‖^2 := by
  obtain ⟨L,h⟩ := h
  let w := weight (n:=n) f L
  let a (i : Wire n) := ‖ψ i‖
  have h0 := (Bool.and_eq_true_iff.mp h).1
  have lim : n ≤ 4 ∧ 0 ≤ s.k := of_decide_eq_true h0
  have hk : (0:ℝ) ≤ s.k := by exact_mod_cast lim.2
  have hl : 0 ≤ lateral f n := by
    have h4 : 0 ≤ 4 - (n:ℝ) := sub_nonneg.mpr (by exact_mod_cast lim.1)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h4) f.hu) f.hv
  have hw (i : Wire n) : 0 < w i := (transfer h f i).1
  have live (j : Fin n) :
      (∑ i : Wire n, (s.k:ℝ)*(if i.1=i.2.2 j then 2*cross (ψ i) (ψ (bf j i)) else 0))
      ≤ ∑ i, liveCoeff s i j * w (bf j i) * (a i)^2 / w i := by
    refine le_trans ?_ (edge (bf j) (bf_inv j) w hw a (fun i => liveCoeff s i j)
      (fun i => by unfold liveCoeff; split <;> positivity)
      (fun i => by simp [liveCoeff,bf]))
    apply Finset.sum_le_sum
    intro i _
    unfold liveCoeff a
    split
    · have cc := (le_abs_self _).trans (cross_le (ψ i) (ψ (bf j i)))
      linear_combination 2*(s.k:ℝ)*cc
    · simp
  have other :
      (∑ i, (s.dx i.1 i.2.1:ℝ)*cross (ψ i) (ψ (af i))) ≤
      ∑ i, pairCoeff s i * w (af i) * (a i)^2 / w i := by
    refine le_trans ?_ (edge af af_inv w hw a (pairCoeff s)
      (fun _ => abs_nonneg _) (fun i => by simp [pairCoeff, Star.dx, af]))
    apply Finset.sum_le_sum
    intro i _
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cross_le _ _) (abs_nonneg _)
  have field :
      (∑ i, (s.k:ℝ)*lateral f n * cross (ψ i) (f.phase i.1 * ψ (rf i))) ≤
      ∑ i, (s.k:ℝ)*lateral f n * w (rf i) * (a i)^2 / w i := by
    refine le_trans ?_ (edge rf rf_inv w hw a (fun _ => (s.k:ℝ)*lateral f n)
      (fun _ => mul_nonneg hk hl) (fun _ => rfl))
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc _ (a i)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk hl)
    refine (le_abs_self _).trans ((cross_le _ _).trans ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (f.small _))
      (norm_nonneg _)
  have ll := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => live j)
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun j i =>
    liveCoeff s i j * w (bf j i) * (a i)^2 / w i)] at ll
  have rows (i : Wire n) :
      (∑ j, liveCoeff s i j * w (bf j i) * (a i)^2 / w i)
      + pairCoeff s i * w (af i) * (a i)^2 / w i
      + (s.k:ℝ)*lateral f n * w (rf i) * (a i)^2 / w i
      + (s.b:ℝ)*zrow f i*‖ψ i‖^2 + (s.ds i.1 i.2.1:ℝ)*‖ψ i‖^2 ≤
      (s.c:ℝ)*‖ψ i‖^2 := by
    have hh := mul_le_mul_of_nonneg_right (transfer h f i).2 (sq_nonneg (a i))
    unfold budget at hh
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    have hp := hw i
    change 0 < weight f L i at hp
    unfold w a at *
    field_simp
    linear_combination hh
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rows i)
  simp only [cell, spin, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at all ⊢
  simp only [mul_assoc] at field ll other all ⊢
  linarith only [all,ll,other,field]


/-- Two Pauli correlations plus the spectator's four Bell probabilities. -/
structure Point where
  t : ℝ
  z : ℝ
  p : Four ℝ

def linear (m p : Four ℝ) : ℝ :=
  m.a*p.a + m.b*p.b + m.c*p.c + m.d*p.d

def Star.eval (s : Star) (x : Point) : ℝ :=
  s.k*x.t + s.b*x.z + 2*linear ⟨s.d.a,s.d.b,s.d.c,s.d.d⟩ x.p

def coord (ψ : Wire n → ℂ) (i : Wire n) : Four ℝ :=
  let plus := (‖ψ i‖^2 + cross (ψ i) (ψ (af i)))/2
  let minus := (‖ψ i‖^2 - cross (ψ i) (ψ (af i)))/2
  if i.1 = i.2.1 then ⟨plus,minus,0,0⟩ else ⟨0,0,plus,minus⟩

def purePoint (ψ : Wire n → ℂ) (f : Field) : Point :=
  ⟨∑ i, spin ψ f i, ∑ i, zrow f i * ‖ψ i‖^2,
    ⟨∑ i, (coord ψ i).a, ∑ i, (coord ψ i).b, ∑ i, (coord ψ i).c,
      ∑ i, (coord ψ i).d⟩⟩

theorem pure_eq (s : Star) (ψ : Wire n → ℂ) (f : Field) :
    s.eval (purePoint ψ f) = ∑ i, cell ψ f s i := by
  simp only [Star.eval, purePoint, linear, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cell coord Star.ds Star.dx
  by_cases h : i.1 = i.2.1 <;> simp only [h, ↓reduceIte] <;>
    push_cast <;> ring

/-- Allow normalized pure states, arbitrary finite mixtures and coordinatewise
limits of such ensembles. The latter also covers convergent countable mixtures. -/
inductive Ensemble (n : ℕ) : Point → Prop
  | pure (ψ : Wire n → ℂ) (f : Field) (unit : ∑ i, ‖ψ i‖^2 = 1) :
      Ensemble n (purePoint ψ f)
  | mix {x y : Point} (hx : Ensemble n x) (hy : Ensemble n y)
      (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
      Ensemble n ⟨t*x.t+(1-t)*y.t,t*x.z+(1-t)*y.z,
        ⟨t*x.p.a+(1-t)*y.p.a,t*x.p.b+(1-t)*y.p.b,
         t*x.p.c+(1-t)*y.p.c,t*x.p.d+(1-t)*y.p.d⟩⟩
  | lim (x : ℕ → Point) (y : Point) (hx : ∀ i, Ensemble n (x i))
      (ht : Filter.Tendsto (fun i => (x i).t) Filter.atTop (nhds y.t))
      (hz : Filter.Tendsto (fun i => (x i).z) Filter.atTop (nhds y.z))
      (ha : Filter.Tendsto (fun i => (x i).p.a) Filter.atTop (nhds y.p.a))
      (hb : Filter.Tendsto (fun i => (x i).p.b) Filter.atTop (nhds y.p.b))
      (hc : Filter.Tendsto (fun i => (x i).p.c) Filter.atTop (nhds y.p.c))
      (hd : Filter.Tendsto (fun i => (x i).p.d) Filter.atTop (nhds y.p.d)) :
      Ensemble n y

theorem certified {s : Star} (h : Certified n s) {x : Point}
    (hx : Ensemble n x) : s.eval x ≤ s.c := by
  induction hx with
  | pure ψ f u =>
    rw [pure_eq]
    simpa [u] using energy h ψ f
  | @mix x y _ _ t lo hi a b =>
    unfold Star.eval linear at *
    have ht : 0 ≤ 1-t := by linarith
    linear_combination t*a+(1-t)*b
  | lim x y _ ht hz ha hb hc hd ih =>
    apply le_of_tendsto_of_tendsto
      (f:=fun i => s.eval (x i)) (g:=fun _ => (s.c:ℝ))
      (b:=Filter.atTop) _ tendsto_const_nhds (Filter.Eventually.of_forall ih)
    unfold Star.eval linear
    exact ((ht.const_mul _).add (hz.const_mul _)).add
      ((((ha.const_mul _).add (hb.const_mul _)).add (hc.const_mul _)).add
         (hd.const_mul _ ) |>.const_mul _)


/-- Ensemble after each possible live-path count. -/
structure Tree where
  f : Point
  t : Point
  o : Point
  hf : Ensemble 4 f
  ht : Ensemble 2 t
  ho : Ensemble 1 o

def Tree.h (x : Tree) := (9*x.f.t + 6*x.t.t + x.o.t)/128
def Tree.e (x : Tree) := 1/2 - (9*x.f.z + 6*x.t.z + x.o.z)/128
def Tree.bell (x : Tree) := (1-x.e+x.h)/2

/-- The two equalities constrain all four probabilities in each reduced state. -/
structure Shared extends Tree where
  eq2 : t.p = f.p
  eq1 : o.p = f.p

def score (x : Shared) (e h y : ℝ) : ℝ :=
  x.toTree.bell + linear ⟨(1-e+h)/2,(1-e-h)/2,(e+y)/2,(e-y)/2⟩ x.f.p

theorem between {s l r h y k b j v lo mi hi top : ℝ}
    (hs : l ≤ s) (ht : s ≤ r)
    (left : lo+l*mi+(l*k+b)*hi+(l*j+v)*top ≤ 10502/10000)
    (right : lo+r*mi+(r*k+b)*hi+(r*j+v)*top ≤ 10502/10000)
    (extra : h*hi+y*top ≤ (s*k+b)*hi+(s*j+v)*top) :
    lo+s*mi+h*hi+y*top ≤ 10502/10000 := by
  rcases le_total 0 (mi+k*hi+j*top) with hp|hp
  · linear_combination right + extra + (mi+k*hi+j*top)*ht
  · have hp0 := neg_nonneg.mpr hp
    linear_combination left + extra + (-(mi+k*hi+j*top))*hs

end
end ErasureStar

namespace ErasureStar
set_option autoImplicit false
set_option maxHeartbeats 3000000
/- Generated by star_search.py. Each integer comparison reduces in the Lean kernel. -/
theorem star0 : Certified 1 ⟨62500,62500,⟨0,0,0,0⟩,287847⟩ := by
  refine ⟨[⟨115296169616,230592393122,265501287489,185113986843,69817763337,34908868970⟩,
   ⟨10000,80387337268,160774637216,160774637216,80387309948,10000⟩,
   ⟨115296169616,230592393122,265501287489,185113986843,69817763337,34908868970⟩,
   ⟨10000,80387337268,160774637216,160774637216,80387309948,10000⟩,
   ⟨10000,80387309944,160774637216,160774637216,80387337273,10000⟩,
   ⟨34908868968,69817763337,185113986836,265501287491,230592393122,115296169623⟩,
   ⟨10000,80387309944,160774637216,160774637216,80387337273,10000⟩,
   ⟨34908868968,69817763337,185113986836,265501287491,230592393122,115296169623⟩], ?_⟩
  decide +kernel

theorem star1 : Certified 1 ⟨312500,406250,⟨0,0,0,0⟩,1775913⟩ := by
  refine ⟨[⟨247754987799,658661752451,757879593560,569947698333,159040933681,59823092572⟩,
   ⟨10000,226542170044,419640479089,419640479089,193098319046,10000⟩,
   ⟨247754987799,658661752451,757879593560,569947698333,159040933681,59823092572⟩,
   ⟨10000,226542170044,419640479089,419640479089,193098319046,10000⟩,
   ⟨10000,193098319027,419640479092,419640479092,226542170065,10000⟩,
   ⟨59823092566,159040933685,569947698298,757879593554,658661752435,247754987822⟩,
   ⟨10000,193098319027,419640479092,419640479092,226542170065,10000⟩,
   ⟨59823092566,159040933685,569947698298,757879593554,658661752435,247754987822⟩], ?_⟩
  decide +kernel

theorem star2 : Certified 1 ⟨1250000,2000000,⟨0,0,0,0⟩,8500001⟩ := by
  refine ⟨[⟨41225936686,142187474226,162379787118,129399038110,28437500570,8245187678⟩,
   ⟨10000,45891613221,79545426675,79545426675,33653823453,10000⟩,
   ⟨41225936686,142187474226,162379787118,129399038110,28437500570,8245187678⟩,
   ⟨10000,45891613221,79545426675,79545426675,33653823453,10000⟩,
   ⟨10000,33653823453,79545426675,79545426675,45891613222,10000⟩,
   ⟨8245187678,28437500570,129399038109,162379787118,142187474225,41225936686⟩,
   ⟨10000,33653823453,79545426675,79545426675,45891613222,10000⟩,
   ⟨8245187678,28437500570,129399038109,162379787118,142187474225,41225936686⟩], ?_⟩
  decide +kernel

theorem star3 : Certified 1 ⟨250000,500000,⟨0,0,0,0⟩,2081139⟩ := by
  refine ⟨[⟨32057060966,148691126025,167618233834,140763318238,24129253179,5202145370⟩,
   ⟨10000,42868211566,69128131338,69128131338,26259929773,10000⟩,
   ⟨32057060966,148691126025,167618233834,140763318238,24129253179,5202145370⟩,
   ⟨10000,42868211566,69128131338,69128131338,26259929773,10000⟩,
   ⟨10000,26259929772,69128131339,69128131339,42868211567,10000⟩,
   ⟨5202145370,24129253180,140763318234,167618233831,148691126022,32057060968⟩,
   ⟨10000,26259929772,69128131339,69128131339,42868211567,10000⟩,
   ⟨5202145370,24129253180,140763318234,167618233831,148691126022,32057060968⟩], ?_⟩
  decide +kernel

theorem star4 : Certified 1 ⟨125000,312500,⟨0,0,0,0⟩,1282761⟩ := by
  refine ⟨[⟨22783826536,142188641460,157835891028,138037741358,18632926434,2985676866⟩,
   ⟨10000,35358105718,53199560437,53199560437,17841464719,10000⟩,
   ⟨22783826536,142188641460,157835891028,138037741358,18632926434,2985676866⟩,
   ⟨10000,35358105718,53199560437,53199560437,17841464719,10000⟩,
   ⟨10000,17841464720,53199560437,53199560437,35358105717,10000⟩,
   ⟨2985676866,18632926433,138037741361,157835891030,142188641463,22783826535⟩,
   ⟨10000,17841464720,53199560437,53199560437,35358105717,10000⟩,
   ⟨2985676866,18632926433,138037741361,157835891030,142188641463,22783826535⟩], ?_⟩
  decide +kernel

theorem star5 : Certified 1 ⟨625000,2187500,⟨0,0,0,0⟩,8867987⟩ := by
  refine ⟨[⟨294890326780,2359122614237,2101958303388,232568040851,222676599909,27834574989⟩,
   ⟨10000,23231695838,462604869578,502140782086,62767608346,10000⟩,
   ⟨294890326780,2359122614237,2101958303388,232568040851,222676599909,27834574989⟩,
   ⟨10000,23231695838,462604869578,502140782086,62767608346,10000⟩,
   ⟨10000,62767608346,502140782086,462604869578,23231695838,10000⟩,
   ⟨27834574989,222676599909,232568040851,2101958303388,2359122614237,294890326780⟩,
   ⟨10000,62767608346,502140782086,462604869578,23231695838,10000⟩,
   ⟨27834574989,222676599909,232568040851,2101958303388,2359122614237,294890326780⟩], ?_⟩
  decide +kernel

theorem star6 : Certified 1 ⟨1250000,6250000,⟨0,0,0,0⟩,25165933⟩ := by
  refine ⟨[⟨23615362854,188922902835,199894858248,177846917595,12539377614,1567422202⟩,
   ⟨10000,24714120982,31211011218,31211011218,6496900236,10000⟩,
   ⟨23615362854,188922902835,199894858248,177846917595,12539377614,1567422202⟩,
   ⟨10000,24714120982,31211011218,31211011218,6496900236,10000⟩,
   ⟨10000,6496900236,31211011218,31211011218,24714120982,10000⟩,
   ⟨1567422202,12539377614,177846917595,199894858248,188922902835,23615362854⟩,
   ⟨10000,6496900236,31211011218,31211011218,24714120982,10000⟩,
   ⟨1567422202,12539377614,177846917595,199894858248,188922902835,23615362854⟩], ?_⟩
  decide +kernel

theorem star7 : Certified 1 ⟨1250000,10000000,⟨0,0,0,0⟩,40103987⟩ := by
  refine ⟨[⟨23502698950,188021591597,194864687032,172339573145,7820680498,977585062⟩,
   ⟨10000,15403631624,17956479834,17956479834,2552858210,10000⟩,
   ⟨23502698950,188021591597,194864687032,172339573145,7820680498,977585062⟩,
   ⟨10000,15403631624,17956479834,17956479834,2552858210,10000⟩,
   ⟨10000,2552858210,17956479834,17956479834,15403631624,10000⟩,
   ⟨977585062,7820680498,172339573145,194864687032,188021591597,23502698950⟩,
   ⟨10000,2552858210,17956479834,17956479834,15403631624,10000⟩,
   ⟨977585062,7820680498,172339573145,194864687032,188021591597,23502698950⟩], ?_⟩
  decide +kernel

theorem star8 : Certified 1 ⟨1250000,18750000,⟨0,0,0,0⟩,75055529⟩ := by
  refine ⟨[⟨14985896648,119887173188,122217163382,107564122475,2662845936,332855742⟩,
   ⟨10000,5243130438,5992148073,5992148073,749027634,10000⟩,
   ⟨14985896648,119887173188,122217163382,107564122475,2662845936,332855742⟩,
   ⟨10000,5243130438,5992148073,5992148073,749027634,10000⟩,
   ⟨10000,749027634,5992148073,5992148073,5243130438,10000⟩,
   ⟨332855742,2662845936,107564122475,122217163382,119887173188,14985896648⟩,
   ⟨10000,749027634,5992148073,5992148073,5243130438,10000⟩,
   ⟨332855742,2662845936,107564122475,122217163382,119887173188,14985896648⟩], ?_⟩
  decide +kernel

theorem star9 : Certified 1 ⟨125000,125000,⟨0,0,0,0⟩,837253⟩ := by
  refine ⟨[⟨13798,114081,124081,124081,110283,10000⟩,
   ⟨52787,67687,77687,77687,24900,10000⟩,
   ⟨13798,114081,124081,124081,110283,10000⟩,
   ⟨52787,67687,77687,77687,24900,10000⟩,
   ⟨10000,24900,77687,77687,67687,52787⟩,
   ⟨10000,110283,124081,124081,114081,13798⟩,
   ⟨10000,24900,77687,77687,67687,52787⟩,
   ⟨10000,110283,124081,124081,114081,13798⟩], ?_⟩
  decide +kernel

theorem star10 : Certified 1 ⟨1250000,1250000,⟨895757,895757,895757,0⟩,9058854⟩ := by
  refine ⟨[⟨450978,2465720,2569687,2569687,2118710,103967⟩,
   ⟨1059398,1385893,1395893,1395893,336495,10000⟩,
   ⟨401192,2138682,2344550,2344550,1943358,205868⟩,
   ⟨1178056,1592779,1621030,1621030,442975,28251⟩,
   ⟨28251,442975,1621030,1621030,1592779,1178056⟩,
   ⟨205868,1943358,2344550,2344550,2138682,401192⟩,
   ⟨10000,336495,1395893,1395893,1385893,1059398⟩,
   ⟨103967,2118710,2569687,2569687,2465720,450978⟩], ?_⟩
  decide +kernel

theorem star11 : Certified 1 ⟨1250000,1250000,⟨1343635,1343635,0,0⟩,8272198⟩ := by
  refine ⟨[⟨3255528,26044226,26659008,27611088,4822390,4207608⟩,
   ⟨10000,1853722,14701151,14701151,12857429,10000⟩,
   ⟨13602282,15555469,20852368,8006786,6053599,756700⟩,
   ⟨10000,12884281,14724893,14724893,1850612,10000⟩,
   ⟨10000,1850612,14724893,14724893,12884281,10000⟩,
   ⟨756700,6053599,8006786,20852368,15555469,13602282⟩,
   ⟨10000,12857429,14701151,14701151,1853722,10000⟩,
   ⟨4207608,4822390,27611088,26659008,26044226,3255528⟩], ?_⟩
  decide +kernel

theorem star12 : Certified 1 ⟨625000,625000,⟨712422,630714,-1,0⟩,4136013⟩ := by
  refine ⟨[⟨5155296,41298271,37645361,8274437,6782051,10000⟩,
   ⟨10000,3283518,23730714,21024448,648018,80765⟩,
   ⟨11461,21665339,25115576,11857975,9593892,1197615⟩,
   ⟨10000,25162,20436088,23335120,2924194,10000⟩,
   ⟨10000,2924194,23335120,20436088,25162,10000⟩,
   ⟨1197615,9593892,11857975,25115576,21665339,11461⟩,
   ⟨80765,648018,21024448,23730714,3283518,10000⟩,
   ⟨10000,6782051,8274437,37645361,41298271,5155296⟩], ?_⟩
  decide +kernel

theorem star13 : Certified 1 ⟨1250000,1250000,⟨1560837,1093809,-3,0⟩,8259850⟩ := by
  refine ⟨[⟨5769186,35491744,32248934,8376150,5859773,10000⟩,
   ⟨10000,4688052,21728847,18369019,1573465,255240⟩,
   ⟨11504,18068032,23000432,11857929,8255629,1341604⟩,
   ⟨10000,25195,16823383,20072285,3274097,10000⟩,
   ⟨10000,3274097,20072285,16823383,25195,10000⟩,
   ⟨1341604,8255629,11857929,23000432,18068032,11504⟩,
   ⟨255240,1573465,18369019,21728847,4688052,10000⟩,
   ⟨10000,5859773,8376150,32248934,35491744,5769186⟩], ?_⟩
  decide +kernel

theorem star14 : Certified 1 ⟨1250000,1250000,⟨1567592,1100563,13505,0⟩,8273358⟩ := by
  refine ⟨[⟨5892952,35653853,32338918,8443151,5875135,10000⟩,
   ⟨10000,4769970,21840150,18400126,1580637,260691⟩,
   ⟨11545,18102570,23148125,11980074,8293347,1370373⟩,
   ⟨10000,41424,16866460,20187560,3362523,10000⟩,
   ⟨10000,3362523,20187560,16866460,41424,10000⟩,
   ⟨1370373,8293347,11980074,23148125,18102570,11545⟩,
   ⟨260691,1580637,18400126,21840150,4769970,10000⟩,
   ⟨10000,5875135,8443151,32338918,35653853,5892952⟩], ?_⟩
  decide +kernel

theorem star15 : Certified 1 ⟨1250000,1250000,⟨1687010,905515,-4,0⟩,8236084⟩ := by
  refine ⟨[⟨9420766,38002779,32687572,10340225,6244666,10000⟩,
   ⟨10000,7603530,24485348,18999770,2800839,692887⟩,
   ⟨11588,17911813,25930505,14694023,8858622,2194879⟩,
   ⟨10000,25259,16207375,21531179,5349064,10000⟩,
   ⟨10000,5349064,21531179,16207375,25259,10000⟩,
   ⟨2194879,8858622,14694023,25930505,17911813,11588⟩,
   ⟨692887,2800839,18999770,24485348,7603530,10000⟩,
   ⟨10000,6244666,10340225,32687572,38002779,9420766⟩], ?_⟩
  decide +kernel

theorem star16 : Certified 1 ⟨1250000,1250000,⟨1707397,925894,40703,0⟩,8276848⟩ := by
  refine ⟨[⟨9826718,38574301,33021347,10591746,6327982,10000⟩,
   ⟨10000,7874056,24890180,19146343,2842920,722701⟩,
   ⟨11714,18073464,26455113,15095863,8991967,2289467⟩,
   ⟨18425,81239,16374521,21936310,5634603,10000⟩,
   ⟨10000,5634603,21936310,16374521,81239,18425⟩,
   ⟨2289467,8991967,15095863,26455113,18073464,11714⟩,
   ⟨722701,2842920,19146343,24890180,7874056,10000⟩,
   ⟨10000,6327982,10591746,33021347,38574301,9826718⟩], ?_⟩
  decide +kernel

theorem star17 : Certified 1 ⟨1250000,1250000,⟨1810459,669776,0,0⟩,8192852⟩ := by
  refine ⟨[⟨8810939,26644840,21662032,8397710,4579580,10000⟩,
   ⟨10000,7041991,18118505,12994863,2847708,939359⟩,
   ⟨11745,11779519,19220314,11630308,6238944,2061176⟩,
   ⟨10000,25370,10150391,15144936,5019914,10000⟩,
   ⟨10000,5019914,15144936,10150391,25370,10000⟩,
   ⟨2061176,6238944,11630308,19220314,11779519,11745⟩,
   ⟨939359,2847708,12994863,18118505,7041991,10000⟩,
   ⟨10000,4579580,8397710,21662032,26644840,8810939⟩], ?_⟩
  decide +kernel

theorem star18 : Certified 1 ⟨1250000,1250000,⟨1856879,716146,92510,0⟩,8285640⟩ := by
  refine ⟨[⟨9498984,27635021,22245665,8868896,4769268,10000⟩,
   ⟨10000,7501678,18844571,13293701,2953474,1012666⟩,
   ⟨12034,12108127,20144173,12297107,6471342,2222315⟩,
   ⟨38307,122721,10447496,15849188,5496105,10000⟩,
   ⟨10000,5496105,15849188,10447496,122721,38307⟩,
   ⟨2222315,6471342,12297107,20144173,12108127,12034⟩,
   ⟨1012666,2953474,13293701,18844571,7501678,10000⟩,
   ⟨10000,4769268,8868896,22245665,27635021,9498984⟩], ?_⟩
  decide +kernel

theorem star19 : Certified 1 ⟨1250000,1250000,⟨1923685,376357,0,0⟩,8123128⟩ := by
  refine ⟨[⟨6343896,15414905,11817344,5631928,2895593,10000⟩,
   ⟨10000,4996721,11077891,7397487,2214430,908113⟩,
   ⟨12007,6497387,11791969,7449558,3637089,1494121⟩,
   ⟨10000,25561,5196401,8809747,3638906,10000⟩,
   ⟨10000,3638906,8809747,5196401,25561,10000⟩,
   ⟨1494121,3637089,7449558,11791969,6497387,12007⟩,
   ⟨908113,2214430,7397487,11077891,4996721,10000⟩,
   ⟨10000,2895593,5631928,11817344,15414905,6343896⟩], ?_⟩
  decide +kernel

theorem star20 : Certified 1 ⟨1250000,1250000,⟨2014951,467410,181030,0⟩,8305458⟩ := by
  refine ⟨[⟨7160998,16535482,12448161,6223848,3160170,10000⟩,
   ⟨10000,5535103,11932786,7757968,2375355,1025071⟩,
   ⟨12582,6905543,12878419,8201053,3902767,1687171⟩,
   ⟨56526,143396,5523351,9627822,4201340,10000⟩,
   ⟨10000,4201340,9627822,5523351,143396,56526⟩,
   ⟨1687171,3902767,8201053,12878419,6905543,12582⟩,
   ⟨1025071,2375355,7757968,11932786,5535103,10000⟩,
   ⟨10000,3160170,6223848,12448161,16535482,7160998⟩], ?_⟩
  decide +kernel

theorem star21 : Certified 1 ⟨1250000,1250000,⟨1998668,68901,0,0⟩,8032048⟩ := by
  refine ⟨[⟨3705810,7742621,5640075,3203924,1610660,10000⟩,
   ⟨10000,2877507,5830447,3683026,1373454,653369⟩,
   ⟨12368,3183419,6243577,4039054,1847366,880838⟩,
   ⟨10000,25817,2335733,4458519,2148603,10000⟩,
   ⟨10000,2148603,4458519,2335733,25817,10000⟩,
   ⟨880838,1847366,4039054,6243577,3183419,12368⟩,
   ⟨653369,1373454,3683026,5830447,2877507,10000⟩,
   ⟨10000,1610660,3203924,5640075,7742621,3705810⟩], ?_⟩
  decide +kernel

theorem star22 : Certified 1 ⟨1250000,1250000,⟨2189910,262173,260762,0⟩,8409350⟩ := by
  refine ⟨[⟨4081631,8276437,5957991,3506456,1753270,10000⟩,
   ⟨10000,3115935,6224083,3866009,1467093,719231⟩,
   ⟨12738,3370419,6712156,4349023,1955118,960570⟩,
   ⟨46557,107960,2517568,4857459,2411295,10000⟩,
   ⟨10000,2411295,4857459,2517568,107960,46557⟩,
   ⟨960570,1955118,4349023,6712156,3370419,12738⟩,
   ⟨719231,1467093,3866009,6224083,3115935,10000⟩,
   ⟨10000,1753270,3506456,5957991,8276437,4081631⟩], ?_⟩
  decide +kernel

theorem star23 : Certified 1 ⟨1250000,1250000,⟨2259389,33654,33208,0⟩,8373060⟩ := by
  refine ⟨[⟨2156100,4417319,3233445,1931406,969180,10000⟩,
   ⟨10000,1696199,3378963,2155789,897267,434242⟩,
   ⟨11327,1767027,3510433,2284366,1028079,498446⟩,
   ⟨10000,27995,1290265,2494909,1232640,10000⟩,
   ⟨10000,1232640,2494909,1290265,27995,10000⟩,
   ⟨498446,1028079,2284366,3510433,1767027,11327⟩,
   ⟨434242,897267,2155789,3378963,1696199,10000⟩,
   ⟨10000,969180,1931406,3233445,4417319,2156100⟩], ?_⟩
  decide +kernel

theorem star24 : Certified 1 ⟨1250000,1250000,⟨2310091,206079,196695,0⟩,8547738⟩ := by
  refine ⟨[⟨2244679,4609719,3369979,1990954,996015,10000⟩,
   ⟨10000,1748965,3491537,2212788,889469,429253⟩,
   ⟨11778,1849441,3670414,2386311,1072224,518664⟩,
   ⟨19572,53136,1385862,2646388,1304090,10000⟩,
   ⟨10000,1304090,2646388,1385862,53136,19572⟩,
   ⟨518664,1072224,2386311,3670414,1849441,11778⟩,
   ⟨429253,889469,2212788,3491537,1748965,10000⟩,
   ⟨10000,996015,1990954,3369979,4609719,2244679⟩], ?_⟩
  decide +kernel

theorem star25 : Certified 1 ⟨1250000,1250000,⟨2228084,17158,3539,0⟩,8356396⟩ := by
  refine ⟨[⟨1215660,2546392,1892809,1114354,562277,10000⟩,
   ⟨10000,976370,1942723,1249827,516494,243020⟩,
   ⟨11195,1023862,2019247,1321187,595794,281187⟩,
   ⟨10000,25140,759405,1432922,698657,10000⟩,
   ⟨10000,698657,1432922,759405,25140,10000⟩,
   ⟨281187,595794,1321187,2019247,1023862,11195⟩,
   ⟨243020,516494,1249827,1942723,976370,10000⟩,
   ⟨10000,562277,1114354,1892809,2546392,1215660⟩], ?_⟩
  decide +kernel

theorem star26 : Certified 1 ⟨1250000,1250000,⟨2181423,276165,257110,0⟩,8461656⟩ := by
  refine ⟨[⟨1293607,2712695,2001626,1146004,573466,10000⟩,
   ⟨10000,1015287,2028068,1278142,480474,225113⟩,
   ⟨12504,1110440,2186906,1429303,643998,303665⟩,
   ⟨15878,46556,854774,1585987,771891,10000⟩,
   ⟨10000,771891,1585987,854774,46556,15878⟩,
   ⟨303665,643998,1429303,2186906,1110440,12504⟩,
   ⟨225113,480474,1278142,2028068,1015287,10000⟩,
   ⟨10000,573466,1146004,2001626,2712695,1293607⟩], ?_⟩
  decide +kernel

theorem star27 : Certified 1 ⟨1250000,1250000,⟨1250479,0,0,0⟩,7492602⟩ := by
  refine ⟨[⟨152031,410282,348176,171797,91873,10000⟩,
   ⟨10000,145683,289416,193607,57897,18023⟩,
   ⟨15045,198473,348330,238269,112654,39287⟩,
   ⟨10000,27526,169572,245783,103737,10000⟩,
   ⟨10000,103737,245783,169572,27526,10000⟩,
   ⟨39287,112654,238269,348330,198473,15045⟩,
   ⟨18023,57897,193607,289416,145683,10000⟩,
   ⟨10000,91873,171797,348176,410282,152031⟩], ?_⟩
  decide +kernel

theorem star28 : Certified 1 ⟨1250000,1250000,⟨1609677,538797,538797,0⟩,8144808⟩ := by
  refine ⟨[⟨351132,813187,632553,320934,160436,10000⟩,
   ⟨10000,284875,569509,351992,92691,35332⟩,
   ⟨16457,369542,693719,465209,213304,88729⟩,
   ⟨11811,42093,317387,515632,238527,10000⟩,
   ⟨10000,238527,515632,317387,42093,11811⟩,
   ⟨88729,213304,465209,693719,369542,16457⟩,
   ⟨35332,92691,351992,569509,284875,10000⟩,
   ⟨10000,160436,320934,632553,813187,351132⟩], ?_⟩
  decide +kernel

theorem star29 : Certified 1 ⟨1250000,1250000,⟨2088301,6142,4057,0⟩,8223952⟩ := by
  refine ⟨[⟨703024,1509812,1140183,656877,333481,10000⟩,
   ⟨10000,577967,1143420,735370,292565,132648⟩,
   ⟨11659,620213,1213317,801083,361443,165123⟩,
   ⟨10000,25437,469957,858751,414231,10000⟩,
   ⟨10000,414231,858751,469957,25437,10000⟩,
   ⟨165123,361443,801083,1213317,620213,11659⟩,
   ⟨132648,292565,735370,1143420,577967,10000⟩,
   ⟨10000,333481,656877,1140183,1509812,703024⟩], ?_⟩
  decide +kernel

theorem star30 : Certified 1 ⟨1250000,1250000,⟨2816634,85159,85079,0⟩,9248220⟩ := by
  refine ⟨[⟨742039,1579785,1213378,740727,375095,10000⟩,
   ⟨10351,622038,1223681,821380,389122,179736⟩,
   ⟨10000,598591,1181633,780455,347614,160201⟩,
   ⟨10000,25525,458949,845018,411594,10000⟩,
   ⟨10000,411594,845018,458949,25525,10000⟩,
   ⟨160201,347614,780455,1181633,598591,10000⟩,
   ⟨179736,389122,821380,1223681,622038,10351⟩,
   ⟨10000,375095,740727,1213378,1579785,742039⟩], ?_⟩
  decide +kernel

theorem star31 : Certified 2 ⟨1250000,1250000,⟨0,0,0,0⟩,6403883⟩ := by
  refine ⟨[⟨87093490343,174187073568,136001209676,97815245888,48907629436,10000⟩,
   ⟨10000,62639732031,125279445864,87093551511,48907623665,24453795987⟩,
   ⟨10000,20000,38185938824,76371828026,38185909202,10000⟩,
   ⟨87093490343,174187073568,136001209676,97815245888,48907629436,10000⟩,
   ⟨10000,62639732031,125279445864,87093551511,48907623665,24453795987⟩,
   ⟨10000,20000,38185938824,76371828026,38185909202,10000⟩,
   ⟨10000,38185909199,76371828026,38185938826,20000,10000⟩,
   ⟨24453795985,48907623665,87093551509,125279445864,62639732035,10000⟩,
   ⟨10000,48907629433,97815245888,136001209674,174187073568,87093490349⟩,
   ⟨10000,38185909199,76371828026,38185938826,20000,10000⟩,
   ⟨24453795985,48907623665,87093551509,125279445864,62639732035,10000⟩,
   ⟨10000,48907629433,97815245888,136001209674,174187073568,87093490349⟩], ?_⟩
  decide +kernel

theorem star32 : Certified 2 ⟨250000,325000,⟨0,0,0,0⟩,1529419⟩ := by
  refine ⟨[⟨127133098979,438691784886,396147398719,163047266776,78458563964,10000⟩,
   ⟨10000,119996000609,249367555002,200849034033,100644211790,29166742149⟩,
   ⟨10000,20000,110114020340,165421736373,55307736034,10000⟩,
   ⟨127133098979,438691784886,396147398719,163047266776,78458563964,10000⟩,
   ⟨10000,119996000609,249367555002,200849034033,100644211790,29166742149⟩,
   ⟨10000,20000,110114020340,165421736373,55307736034,10000⟩,
   ⟨10000,55307736017,165421736389,110114020372,20000,10000⟩,
   ⟨29166742141,100644211803,200849034016,249367554999,119996000645,10000⟩,
   ⟨10000,78458563941,163047266777,396147398652,438691784832,127133099017⟩,
   ⟨10000,55307736017,165421736389,110114020372,20000,10000⟩,
   ⟨29166742141,100644211803,200849034016,249367554999,119996000645,10000⟩,
   ⟨10000,78458563941,163047266777,396147398652,438691784832,127133099017⟩], ?_⟩
  decide +kernel

theorem star33 : Certified 2 ⟨250000,400000,⟨0,0,0,0⟩,1792839⟩ := by
  refine ⟨[⟨19012885981,112591803141,107677079297,27150643938,13052491800,10000⟩,
   ⟨10000,23400995919,48676700255,43321366643,21712075671,3666423365⟩,
   ⟨10000,20000,27581307472,35444876248,7863588776,10000⟩,
   ⟨19012885981,112591803141,107677079297,27150643938,13052491800,10000⟩,
   ⟨10000,23400995919,48676700255,43321366643,21712075671,3666423365⟩,
   ⟨10000,20000,27581307472,35444876248,7863588776,10000⟩,
   ⟨10000,7863588776,35444876247,27581307471,20000,10000⟩,
   ⟨3666423365,21712075671,43321366644,48676700256,23400995918,10000⟩,
   ⟨10000,13052491800,27150643938,107677079299,112591803143,19012885981⟩,
   ⟨10000,7863588776,35444876247,27581307471,20000,10000⟩,
   ⟨3666423365,21712075671,43321366644,48676700256,23400995918,10000⟩,
   ⟨10000,13052491800,27150643938,107677079299,112591803143,19012885981⟩], ?_⟩
  decide +kernel

theorem star34 : Certified 2 ⟨625000,1250000,⟨0,0,0,0⟩,5395781⟩ := by
  refine ⟨[⟨649989807289,3249949036444,103318767819,257253607684,59776148573,10000⟩,
   ⟨10000,114640506923,555233630492,117816963882,514507219337,102901443672⟩,
   ⟨14375093512,10000,10000,781554800298,156310961281,10000⟩,
   ⟨649989807289,3249949036444,103318767819,257253607684,59776148573,10000⟩,
   ⟨10000,114640506923,555233630492,117816963882,514507219337,102901443672⟩,
   ⟨14375093512,10000,10000,781554800298,156310961281,10000⟩,
   ⟨10000,156310961579,781554800298,10000,10000,14375093485⟩,
   ⟨102901443867,514507219337,117816964074,555233630492,114640506704,10000⟩,
   ⟨10000,59776148687,257253607684,103318767822,3249949036444,649989806051⟩,
   ⟨10000,156310961579,781554800298,10000,10000,14375093485⟩,
   ⟨102901443867,514507219337,117816964074,555233630492,114640506704,10000⟩,
   ⟨10000,59776148687,257253607684,103318767822,3249949036444,649989806051⟩], ?_⟩
  decide +kernel

theorem star35 : Certified 2 ⟨1250000,3125000,⟨0,0,0,0⟩,13144513⟩ := by
  refine ⟨[⟨19351916105,116111496631,100750794749,8288708110,4297503887,10000⟩,
   ⟨10000,11297690351,21790172589,22965041242,14967058805,2494509801⟩,
   ⟨10000,20000,18865557716,22638658674,3773120958,10000⟩,
   ⟨19351916105,116111496631,100750794749,8288708110,4297503887,10000⟩,
   ⟨10000,11297690351,21790172589,22965041242,14967058805,2494509801⟩,
   ⟨10000,20000,18865557716,22638658674,3773120958,10000⟩,
   ⟨10000,3773120958,22638658676,18865557717,20000,10000⟩,
   ⟨2494509801,14967058806,22965041242,21790172589,11297690352,10000⟩,
   ⟨10000,4297503886,8288708110,100750794741,116111496623,19351916105⟩,
   ⟨10000,3773120958,22638658676,18865557717,20000,10000⟩,
   ⟨2494509801,14967058806,22965041242,21790172589,11297690352,10000⟩,
   ⟨10000,4297503886,8288708110,100750794741,116111496623,19351916105⟩], ?_⟩
  decide +kernel

theorem star36 : Certified 2 ⟨312500,1093750,⟨0,0,0,0⟩,4491963⟩ := by
  refine ⟨[⟨802733236162,4013666180808,28711488968,86998987434,12806598010,10000⟩,
   ⟨10000,44216032655,312636964508,60159030234,375560337505,75112067466⟩,
   ⟨1805376398,10000,10000,565817482741,113163497791,10000⟩,
   ⟨802733236162,4013666180808,28711488968,86998987434,12806598010,10000⟩,
   ⟨10000,44216032655,312636964508,60159030234,375560337505,75112067466⟩,
   ⟨1805376398,10000,10000,565817482741,113163497791,10000⟩,
   ⟨10000,113163497843,565817482741,10000,10000,1805376397⟩,
   ⟨75112067501,375560337505,60159030261,312636964508,44216032635,10000⟩,
   ⟨10000,12806598016,86998987434,28711488967,4013666180808,802733235790⟩,
   ⟨10000,113163497843,565817482741,10000,10000,1805376397⟩,
   ⟨75112067501,375560337505,60159030261,312636964508,44216032635,10000⟩,
   ⟨10000,12806598016,86998987434,28711488967,4013666180808,802733235790⟩], ?_⟩
  decide +kernel

theorem star37 : Certified 2 ⟨625000,3125000,⟨0,0,0,0⟩,12665211⟩ := by
  refine ⟨[⟨144772341525,723861707626,2132849836,7300007279,781308927,10000⟩,
   ⟨10000,3880561290,36982431157,6976255821,47835954131,9567190826⟩,
   ⟨77613175,10000,10000,71910946769,14382190558,10000⟩,
   ⟨144772341525,723861707626,2132849836,7300007279,781308927,10000⟩,
   ⟨10000,3880561290,36982431157,6976255821,47835954131,9567190826⟩,
   ⟨77613175,10000,10000,71910946769,14382190558,10000⟩,
   ⟨10000,14382190559,71910946769,10000,10000,77613175⟩,
   ⟨9567190826,47835954131,6976255821,36982431157,3880561290,10000⟩,
   ⟨10000,781308927,7300007279,2132849836,723861707626,144772341516⟩,
   ⟨10000,14382190559,71910946769,10000,10000,77613175⟩,
   ⟨9567190826,47835954131,6976255821,36982431157,3880561290,10000⟩,
   ⟨10000,781308927,7300007279,2132849836,723861707626,144772341516⟩], ?_⟩
  decide +kernel

theorem star38 : Certified 2 ⟨250000,2000000,⟨0,0,0,0⟩,8041523⟩ := by
  refine ⟨[⟨204375430838,1021877154189,992111216,3844703052,267300484,10000⟩,
   ⟨10000,2132842311,30917245937,5856329472,42431392573,8486278513⟩,
   ⟨16658179,10000,10000,63701998637,12740400853,10000⟩,
   ⟨204375430838,1021877154189,992111216,3844703052,267300484,10000⟩,
   ⟨10000,2132842311,30917245937,5856329472,42431392573,8486278513⟩,
   ⟨16658179,10000,10000,63701998637,12740400853,10000⟩,
   ⟨10000,12740400855,63701998637,10000,10000,16658179⟩,
   ⟨8486278515,42431392573,5856329472,30917245937,2132842311,10000⟩,
   ⟨10000,267300484,3844703052,992111216,1021877154189,204375430808⟩,
   ⟨10000,12740400855,63701998637,10000,10000,16658179⟩,
   ⟨8486278515,42431392573,5856329472,30917245937,2132842311,10000⟩,
   ⟨10000,267300484,3844703052,992111216,1021877154189,204375430808⟩], ?_⟩
  decide +kernel

theorem star39 : Certified 2 ⟨625000,9375000,⟨0,0,0,0⟩,37555501⟩ := by
  refine ⟨[⟨31653978948,189923873685,158308110476,195923747,157718008,10000⟩,
   ⟨10000,2369118805,2943171013,4087704679,4216370965,702728494⟩,
   ⟨10000,20000,5271767063,6326109543,1054362480,10000⟩,
   ⟨31653978948,189923873685,158308110476,195923747,157718008,10000⟩,
   ⟨10000,2369118805,2943171013,4087704679,4216370965,702728494⟩,
   ⟨10000,20000,5271767063,6326109543,1054362480,10000⟩,
   ⟨10000,1054362480,6326109543,5271767063,20000,10000⟩,
   ⟨702728494,4216370965,4087704679,2943171013,2369118805,10000⟩,
   ⟨10000,157718008,195923747,158308110476,189923873685,31653978948⟩,
   ⟨10000,1054362480,6326109543,5271767063,20000,10000⟩,
   ⟨702728494,4216370965,4087704679,2943171013,2369118805,10000⟩,
   ⟨10000,157718008,195923747,158308110476,189923873685,31653978948⟩], ?_⟩
  decide +kernel

theorem star40 : Certified 2 ⟨78125,78125,⟨0,0,0,0⟩,563717⟩ := by
  refine ⟨[⟨15730,68264,78264,78264,62534,10000⟩,
   ⟨13915,43646,53646,53646,39732,10000⟩,
   ⟨13194,23194,33194,33194,20000,10000⟩,
   ⟨15730,68264,78264,78264,62534,10000⟩,
   ⟨13915,43646,53646,53646,39732,10000⟩,
   ⟨13194,23194,33194,33194,20000,10000⟩,
   ⟨10000,20000,33194,33194,23194,13194⟩,
   ⟨10000,39732,53646,53646,43646,13915⟩,
   ⟨10000,62534,78264,78264,68264,15730⟩,
   ⟨10000,20000,33194,33194,23194,13194⟩,
   ⟨10000,39732,53646,53646,43646,13915⟩,
   ⟨10000,62534,78264,78264,68264,15730⟩], ?_⟩
  decide +kernel

theorem star41 : Certified 2 ⟨1250000,1250000,⟨2302325,2302325,2302325,0⟩,12447556⟩ := by
  refine ⟨[⟨47891,363998,389481,389481,341590,25483⟩,
   ⟨181051,237843,255046,255046,73995,17203⟩,
   ⟨26719,271804,281804,281804,255084,10000⟩,
   ⟨66171,147987,529922,529922,463751,381935⟩,
   ⟨37473,203821,221100,221100,183627,17279⟩,
   ⟨166012,198371,209255,209255,43243,10884⟩,
   ⟨10884,43243,209255,209255,198371,166012⟩,
   ⟨17279,183627,221100,221100,203821,37473⟩,
   ⟨381935,463751,529922,529922,147987,66171⟩,
   ⟨10000,255084,281804,281804,271804,26719⟩,
   ⟨17203,73995,255046,255046,237843,181051⟩,
   ⟨25483,341590,389481,389481,363998,47891⟩], ?_⟩
  decide +kernel

theorem star42 : Certified 2 ⟨156250,156250,⟨431686,431686,0,0⟩,1591541⟩ := by
  refine ⟨[⟨3510978,21509072,22148354,22438298,4440204,3800922⟩,
   ⟨11277,1345530,9981069,10036484,8702231,66692⟩,
   ⟨230920,2809580,2911007,2690087,111426,10000⟩,
   ⟨217095,5809227,6424854,6217758,625627,10000⟩,
   ⟨4425842,5158150,8116603,4267819,3535511,577059⟩,
   ⟨10000,5078463,6069161,6069161,1000698,10000⟩,
   ⟨10000,1000698,6069161,6069161,5078463,10000⟩,
   ⟨577059,3535511,4267819,8116603,5158150,4425842⟩,
   ⟨10000,625627,6217758,6424854,5809227,217095⟩,
   ⟨10000,111426,2690087,2911007,2809580,230920⟩,
   ⟨66692,8702231,10036484,9981069,1345530,11277⟩,
   ⟨3800922,4440204,22438298,22148354,21509072,3510978⟩], ?_⟩
  decide +kernel

theorem star43 : Certified 2 ⟨1250000,1250000,⟨3536842,3369713,0,0⟩,12732760⟩ := by
  refine ⟨[⟨5552125,34276578,36203893,36941589,8217137,6289822⟩,
   ⟨11777,4495549,18784355,18782578,14298806,10000⟩,
   ⟨1769191,6132774,6581979,4899653,536071,86865⟩,
   ⟨10000,9306921,12488199,12488199,3191278,10000⟩,
   ⟨7267522,9354952,14073894,7718408,5630977,912035⟩,
   ⟨10000,8102786,9668991,9668991,1576204,10000⟩,
   ⟨10000,1576204,9668991,9668991,8102786,10000⟩,
   ⟨912035,5630977,7718408,14073894,9354952,7267522⟩,
   ⟨10000,3191278,12488199,12488199,9306921,10000⟩,
   ⟨86865,536071,4899653,6581979,6132774,1769191⟩,
   ⟨10000,14298806,18782578,18784355,4495549,11777⟩,
   ⟨6289822,8217137,36941589,36203893,34276578,5552125⟩], ?_⟩
  decide +kernel

theorem star44 : Certified 2 ⟨1250000,1250000,⟨3673275,3195624,1,0⟩,12715252⟩ := by
  refine ⟨[⟨4546864,28425097,31337360,32762263,8884030,5971767⟩,
   ⟨12634,6884053,20318990,20316357,13444937,10000⟩,
   ⟨3110614,7406283,8463594,5554367,1258697,201387⟩,
   ⟨10000,8848873,13978842,13978842,5139970,10000⟩,
   ⟨6682954,9665312,13593689,7658647,4676290,747912⟩,
   ⟨10000,6742985,8027010,8027010,1294025,10000⟩,
   ⟨10000,1294025,8027010,8027010,6742985,10000⟩,
   ⟨747912,4676290,7658647,13593689,9665312,6682954⟩,
   ⟨10000,5139970,13978842,13978842,8848873,10000⟩,
   ⟨201387,1258697,5554367,8463594,7406283,3110614⟩,
   ⟨10000,13444937,20316357,20318990,6884053,12634⟩,
   ⟨5971767,8884030,32762263,31337360,28425097,4546864⟩], ?_⟩
  decide +kernel

theorem star45 : Certified 2 ⟨1250000,1250000,⟨3682731,3205079,18910,0⟩,12734164⟩ := by
  refine ⟨[⟨25127643,64969411,74009799,60237364,20395595,11355208⟩,
   ⟨12634,20847369,46654441,46651807,25817071,10000⟩,
   ⟨8066035,17024341,18784656,11826345,2868039,1107724⟩,
   ⟨10000,17471636,32133967,32133967,14672331,10000⟩,
   ⟨12504261,22206632,28770016,20410810,10708439,4145055⟩,
   ⟨10000,11264236,18375673,18375673,7121437,10000⟩,
   ⟨10000,7121437,18375673,18375673,11264236,10000⟩,
   ⟨4145055,10708439,20410810,28770016,22206632,12504261⟩,
   ⟨10000,14672331,32133967,32133967,17471636,10000⟩,
   ⟨1107724,2868039,11826345,18784656,17024341,8066035⟩,
   ⟨10000,25817071,46651807,46654441,20847369,12634⟩,
   ⟨11355208,20395595,60237364,74009799,64969411,25127643⟩], ?_⟩
  decide +kernel

theorem star46 : Certified 2 ⟨1250000,1250000,⟨3797385,2998078,1,0⟩,12681548⟩ := by
  refine ⟨[⟨7873432,31043346,36704951,36623916,13454003,7792397⟩,
   ⟨13435,13153477,30486819,30483384,17343342,10000⟩,
   ⟨5786470,11824201,13531185,8323967,2286236,579252⟩,
   ⟨10000,11671124,21326838,21326838,9665714,10000⟩,
   ⟨8245809,13933048,17753769,10805331,5118092,1297370⟩,
   ⟨10000,6555539,8782702,8782702,2237162,10000⟩,
   ⟨10000,2237162,8782702,8782702,6555539,10000⟩,
   ⟨1297370,5118092,10805331,17753769,13933048,8245809⟩,
   ⟨10000,9665714,21326838,21326838,11671124,10000⟩,
   ⟨579252,2286236,8323967,13531185,11824201,5786470⟩,
   ⟨10000,17343342,30483384,30486819,13153477,13435⟩,
   ⟨7792397,13454003,36623916,36704951,31043346,7873432⟩], ?_⟩
  decide +kernel

theorem star47 : Certified 2 ⟨1250000,1250000,⟨3825860,3026543,56892,0⟩,12738494⟩ := by
  refine ⟨[⟨4391303,23306704,1392148,4354244,45949,11976⟩,
   ⟨13435,1870416,8471533,1461154,1057008,10000⟩,
   ⟨10000,16858,2072534,3009460,1717048,323582⟩,
   ⟨10000,2922645,2109227,3347096,742426,10000⟩,
   ⟨10000,38897,4772597,1101591,3843379,723990⟩,
   ⟨10000,10000,20220,6591019,1251883,10000⟩,
   ⟨10000,1251883,6591019,20220,10000,10000⟩,
   ⟨723990,3843379,1101591,4772597,38897,10000⟩,
   ⟨10000,742426,3347096,2109227,2922645,10000⟩,
   ⟨323582,1717048,3009460,2072534,16858,10000⟩,
   ⟨10000,1057008,1461154,8471533,1870416,13435⟩,
   ⟨11976,45949,4354244,1392148,23306704,4391303⟩], ?_⟩
  decide +kernel

theorem star48 : Certified 2 ⟨625000,625000,⟨1957133,1373738,0,0⟩,6309695⟩ := by
  refine ⟨[⟨13208815,27758523,37244737,33678665,19128957,9642743⟩,
   ⟨14220,21223350,42711236,42707016,21497886,10000⟩,
   ⟨8544312,17053198,18608181,11471508,2962622,1407639⟩,
   ⟨10000,15036153,29966072,29966072,14939918,10000⟩,
   ⟨9493230,18798218,21209550,13901232,4596244,2184912⟩,
   ⟨10000,4132438,7881522,7881522,3759084,10000⟩,
   ⟨10000,3759084,7881522,7881522,4132438,10000⟩,
   ⟨2184912,4596244,13901232,21209550,18798218,9493230⟩,
   ⟨10000,14939918,29966072,29966072,15036153,10000⟩,
   ⟨1407639,2962622,11471508,18608181,17053198,8544312⟩,
   ⟨10000,21497886,42707016,42711236,21223350,14220⟩,
   ⟨9642743,19128957,33678665,37244737,27758523,13208815⟩], ?_⟩
  decide +kernel

theorem star49 : Certified 2 ⟨625000,625000,⟨1989474,1406055,64495,0⟩,6374366⟩ := by
  refine ⟨[⟨2750653,14803529,1355127,3078180,58301,12576⟩,
   ⟨14220,1737919,5618891,1406463,857130,10000⟩,
   ⟨10000,21909,1968726,2115147,1582071,294047⟩,
   ⟨10000,2063280,2024113,2235938,693658,10000⟩,
   ⟨10151,51854,3182683,1039690,2453687,455725⟩,
   ⟨10000,13063,33084,4209274,796374,10000⟩,
   ⟨10000,796374,4209274,33084,13063,10000⟩,
   ⟨455725,2453687,1039690,3182683,51854,10151⟩,
   ⟨10000,693658,2235938,2024113,2063280,10000⟩,
   ⟨294047,1582071,2115147,1968726,21909,10000⟩,
   ⟨10000,857130,1406463,5618891,1737919,14220⟩,
   ⟨12576,58301,3078180,1355127,14803529,2750653⟩], ?_⟩
  decide +kernel

theorem star50 : Certified 2 ⟨1250000,1250000,⟨4014484,2431503,0,0⟩,12518162⟩ := by
  refine ⟨[⟨1363365,7423206,896768,1757860,24930,12900⟩,
   ⟨14929,1188970,2973264,947592,569826,10000⟩,
   ⟨10000,16792,1329867,1195917,1066935,196048⟩,
   ⟨10000,1176012,1331436,1195243,479891,10000⟩,
   ⟨10000,12460,1690877,685513,1241507,227785⟩,
   ⟨10000,10000,10000,2112285,389842,10000⟩,
   ⟨10000,389842,2112285,10000,10000,10000⟩,
   ⟨227785,1241507,685513,1690877,12460,10000⟩,
   ⟨10000,479891,1195243,1331436,1176012,10000⟩,
   ⟨196048,1066935,1195917,1329867,16792,10000⟩,
   ⟨10000,569826,947592,2973264,1188970,14929⟩,
   ⟨12900,24930,1757860,896768,7423206,1363365⟩], ?_⟩
  decide +kernel

theorem star51 : Certified 2 ⟨1250000,1250000,⟨4141045,2557862,251402,0⟩,12771196⟩ := by
  refine ⟨[⟨1412683,7671132,1067822,1869455,61425,13305⟩,
   ⟨14929,1313690,3120111,1046435,617745,10000⟩,
   ⟨10000,26308,1435567,1284754,1102510,203123⟩,
   ⟨10000,1260287,1494554,1258476,529978,10000⟩,
   ⟨10492,53768,1785561,801592,1283539,236145⟩,
   ⟨10000,16954,37007,2204433,426243,10000⟩,
   ⟨10000,426243,2204433,37007,16954,10000⟩,
   ⟨236145,1283539,801592,1785561,53768,10492⟩,
   ⟨10000,529978,1258476,1494554,1260287,10000⟩,
   ⟨203123,1102510,1284754,1435567,26308,10000⟩,
   ⟨10000,617745,1046435,3120111,1313690,14929⟩,
   ⟨13305,61425,1869455,1067822,7671132,1412683⟩], ?_⟩
  decide +kernel

theorem star52 : Certified 2 ⟨1250000,1250000,⟨4069192,2094530,1,0⟩,12382604⟩ := by
  refine ⟨[⟨721053,3296968,540016,910265,26338,13225⟩,
   ⟨15394,695133,1412849,548950,339941,10000⟩,
   ⟨10000,18413,755711,614300,585878,128028⟩,
   ⟨10000,611501,760276,579196,285737,10000⟩,
   ⟨10000,12987,810486,402713,559841,121963⟩,
   ⟨10000,10000,10000,941949,208126,10000⟩,
   ⟨10000,208126,941949,10000,10000,10000⟩,
   ⟨121963,559841,402713,810486,12987,10000⟩,
   ⟨10000,285737,579196,760276,611501,10000⟩,
   ⟨128028,585878,614300,755711,18413,10000⟩,
   ⟨10000,339941,548950,1412849,695133,15394⟩,
   ⟨13225,26338,910265,540016,3296968,721053⟩], ?_⟩
  decide +kernel

theorem star53 : Certified 2 ⟨1250000,1250000,⟨4269899,2290652,451474,0⟩,12784400⟩ := by
  refine ⟨[⟨913343,3457379,707751,1025324,57748,14996⟩,
   ⟨15385,823515,1543136,642731,397682,10000⟩,
   ⟨10000,28406,856970,708413,615253,162175⟩,
   ⟨10000,706335,912574,640055,339651,10000⟩,
   ⟨12208,48138,902539,518647,590214,155153⟩,
   ⟨10000,19527,34168,1014980,289216,10000⟩,
   ⟨10000,289216,1014980,34168,19527,10000⟩,
   ⟨155153,590214,518647,902539,48138,12208⟩,
   ⟨10000,339651,640055,912574,706335,10000⟩,
   ⟨162175,615253,708413,856970,28406,10000⟩,
   ⟨10000,397682,642731,1543136,823515,15385⟩,
   ⟨14996,57748,1025324,707751,3457379,913343⟩], ?_⟩
  decide +kernel

theorem star54 : Certified 2 ⟨1250000,1250000,⟨4111858,1798636,39463,0⟩,12285234⟩ := by
  refine ⟨[⟨515712,1875629,395608,598373,29113,13433⟩,
   ⟨15648,492046,861995,385924,249699,10000⟩,
   ⟨10000,20369,519482,403536,386932,105977⟩,
   ⟨10000,406122,528028,361830,206040,10000⟩,
   ⟨10000,15194,499126,288573,324189,88308⟩,
   ⟨10000,10000,10000,538649,151172,10000⟩,
   ⟨10000,151172,538649,10000,10000,10000⟩,
   ⟨88308,324189,288573,499126,15194,10000⟩,
   ⟨10000,206040,361830,528028,406122,10000⟩,
   ⟨105977,386932,403536,519482,20369,10000⟩,
   ⟨10000,249699,385924,861995,492046,15648⟩,
   ⟨13433,29113,598373,395608,1875629,515712⟩], ?_⟩
  decide +kernel

theorem star55 : Certified 2 ⟨1250000,1250000,⟨4409185,1995486,576958,0⟩,12820064⟩ := by
  refine ⟨[⟨712804,2003417,555923,720215,52310,15438⟩,
   ⟨15742,629044,988178,481852,320638,10000⟩,
   ⟨10000,29423,628838,504936,429082,151812⟩,
   ⟨10000,506156,668927,418930,262931,10000⟩,
   ⟨12481,40414,585372,398716,347489,122207⟩,
   ⟨10000,19717,28514,597274,231492,10000⟩,
   ⟨10000,231492,597274,28514,19717,10000⟩,
   ⟨122207,347489,398716,585372,40414,12481⟩,
   ⟨10000,262931,418930,668927,506156,10000⟩,
   ⟨151812,429082,504936,628838,29423,10000⟩,
   ⟨10000,320638,481852,988178,629044,15742⟩,
   ⟨15438,52310,720215,555923,2003417,712804⟩], ?_⟩
  decide +kernel

theorem star56 : Certified 2 ⟨1250000,1250000,⟨4258781,1435568,46222,0⟩,12323090⟩ := by
  refine ⟨[⟨390986,1119767,309815,425815,30307,13688⟩,
   ⟨15921,373052,563026,292374,201077,10000⟩,
   ⟨10000,22337,383898,288628,277231,95998⟩,
   ⟨10000,287950,385186,240051,157061,10000⟩,
   ⟨10000,15068,324070,217457,195726,67025⟩,
   ⟨10000,10000,10000,318740,115112,10000⟩,
   ⟨10000,115112,318740,10000,10000,10000⟩,
   ⟨67025,195726,217457,324070,15068,10000⟩,
   ⟨10000,157061,240051,385186,287950,10000⟩,
   ⟨95998,277231,288628,383898,22337,10000⟩,
   ⟨10000,201077,292374,563026,373052,15921⟩,
   ⟨13688,30307,425815,309815,1119767,390986⟩], ?_⟩
  decide +kernel

theorem star57 : Certified 2 ⟨1250000,1250000,⟨4553152,1703454,745113,0⟩,12903592⟩ := by
  refine ⟨[⟨572875,1220144,452643,535521,49635,16018⟩,
   ⟨15914,494710,674004,371768,268458,10000⟩,
   ⟨10000,30682,473302,384367,303902,141240⟩,
   ⟨10000,387133,503392,293680,209837,10000⟩,
   ⟨13095,35998,405674,317103,216206,99222⟩,
   ⟨10000,20475,25938,371488,192289,10000⟩,
   ⟨10000,192289,371488,25938,20475,10000⟩,
   ⟨99222,216206,317103,405674,35998,13095⟩,
   ⟨10000,209837,293680,503392,387133,10000⟩,
   ⟨141240,303902,384367,473302,30682,10000⟩,
   ⟨10000,268458,371768,674004,494710,15914⟩,
   ⟨16018,49635,535521,452643,1220144,572875⟩], ?_⟩
  decide +kernel

theorem star58 : Certified 2 ⟨1250000,1250000,⟨3214053,0,0,0⟩,10521352⟩ := by
  refine ⟨[⟨103943,222757,104186,124323,29744,12952⟩,
   ⟨14486,108013,138005,91065,65672,10000⟩,
   ⟨10000,21636,106588,78022,63787,28160⟩,
   ⟨11320,93764,129980,78690,57271,10000⟩,
   ⟨10000,17062,90225,72367,49290,20916⟩,
   ⟨10000,10000,10000,65785,35948,10000⟩,
   ⟨10000,35948,65785,10000,10000,10000⟩,
   ⟨20916,49290,72367,90225,17062,10000⟩,
   ⟨10000,57271,78690,129980,93764,11320⟩,
   ⟨28160,63787,78022,106588,21636,10000⟩,
   ⟨10000,65672,91065,138005,108013,14486⟩,
   ⟨12952,29744,124323,104186,222757,103943⟩], ?_⟩
  decide +kernel

theorem star59 : Certified 2 ⟨625000,625000,⟨2068642,692423,692423,0⟩,6196046⟩ := by
  refine ⟨[⟨290466,425643,246775,253728,45737,17256⟩,
   ⟨14880,235918,276102,172371,134297,10000⟩,
   ⟨10000,27422,205151,177129,105106,68407⟩,
   ⟨12709,207196,254956,144950,115805,10000⟩,
   ⟨15704,35247,194888,178959,88828,56297⟩,
   ⟨10000,23544,26864,150015,118470,10000⟩,
   ⟨10000,118470,150015,26864,23544,10000⟩,
   ⟨56297,88828,178959,194888,35247,15704⟩,
   ⟨10000,115805,144950,254956,207196,12709⟩,
   ⟨68407,105106,177129,205151,27422,10000⟩,
   ⟨10000,134297,172371,276102,235918,14880⟩,
   ⟨17256,45737,253728,246775,425643,290466⟩], ?_⟩
  decide +kernel

theorem star60 : Certified 2 ⟨1250000,1250000,⟨4263161,1055150,41776,0⟩,12200194⟩ := by
  refine ⟨[⟨278764,680601,231403,299112,30945,13743⟩,
   ⟨15879,268692,370183,212110,152705,10000⟩,
   ⟨10000,23507,271016,202416,189017,76316⟩,
   ⟨10000,203276,273108,163640,115671,10000⟩,
   ⟨10000,15010,214064,157681,122389,48425⟩,
   ⟨10000,10000,10000,192660,83338,10000⟩,
   ⟨10000,83338,192660,10000,10000,10000⟩,
   ⟨48425,122389,157681,214064,15010,10000⟩,
   ⟨10000,115671,163640,273108,203276,10000⟩,
   ⟨76316,189017,202416,271016,23507,10000⟩,
   ⟨10000,152705,212110,370183,268692,15879⟩,
   ⟨13743,30945,299112,231403,680601,278764⟩], ?_⟩
  decide +kernel

theorem star61 : Certified 2 ⟨1250000,1250000,⟨4692292,1655385,1334163,0⟩,13172022⟩ := by
  refine ⟨[⟨495231,759685,404641,427128,54596,21378⟩,
   ⟨15695,405446,481325,291435,232369,10000⟩,
   ⟨11345,33454,359524,312760,200861,128250⟩,
   ⟨11091,329583,401028,224559,180527,10000⟩,
   ⟨19787,41696,312796,281394,142686,89063⟩,
   ⟨10000,30431,36327,251955,182748,10000⟩,
   ⟨10000,182748,251955,36327,30431,10000⟩,
   ⟨89063,142686,281394,312796,41696,19787⟩,
   ⟨10000,180527,224559,401028,329583,11091⟩,
   ⟨128250,200861,312760,359524,33454,11345⟩,
   ⟨10000,232369,291435,481325,405446,15695⟩,
   ⟨21378,54596,427128,404641,759685,495231⟩], ?_⟩
  decide +kernel

theorem star62 : Certified 4 ⟨1250000,1250000,⟨0,0,0,0⟩,7500001⟩ := by
  refine ⟨[⟨19999999397,39999998794,39999998794,39999998794,39999998794,19999999397⟩,
   ⟨14999999808,29999999616,29999999616,29999999616,29999999616,14999999808⟩,
   ⟨10000000205,20000000411,20000000411,20000000411,20000000411,10000000205⟩,
   ⟨5000000599,10000001199,10000001199,10000001199,10000001199,5000000599⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨19999999397,39999998794,39999998794,39999998794,39999998794,19999999397⟩,
   ⟨14999999808,29999999616,29999999616,29999999616,29999999616,14999999808⟩,
   ⟨10000000205,20000000411,20000000411,20000000411,20000000411,10000000205⟩,
   ⟨5000000599,10000001199,10000001199,10000001199,10000001199,5000000599⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨5000000599,10000001199,10000001199,10000001199,10000001199,5000000599⟩,
   ⟨10000000205,20000000411,20000000411,20000000411,20000000411,10000000205⟩,
   ⟨14999999808,29999999616,29999999616,29999999616,29999999616,14999999808⟩,
   ⟨19999999397,39999998794,39999998794,39999998794,39999998794,19999999397⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨5000000599,10000001199,10000001199,10000001199,10000001199,5000000599⟩,
   ⟨10000000205,20000000411,20000000411,20000000411,20000000411,10000000205⟩,
   ⟨14999999808,29999999616,29999999616,29999999616,29999999616,14999999808⟩,
   ⟨19999999397,39999998794,39999998794,39999998794,39999998794,19999999397⟩], ?_⟩
  decide +kernel

theorem star63 : Certified 4 ⟨1250000,1625000,⟨0,0,0,0⟩,8608239⟩ := by
  refine ⟨[⟨141486725878,282973451755,282973451755,282973451755,282973451755,141486725878⟩,
   ⟨23345,46691,46691,46691,46691,23345⟩,
   ⟨15012,30024,30024,30024,30024,15012⟩,
   ⟨29828782098,59657564196,59657564196,59657564196,59657564196,29828782098⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨141486725878,282973451755,282973451755,282973451755,282973451755,141486725878⟩,
   ⟨23345,46691,46691,46691,46691,23345⟩,
   ⟨15012,30024,30024,30024,30024,15012⟩,
   ⟨29828782098,59657564196,59657564196,59657564196,59657564196,29828782098⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨29828782098,59657564196,59657564196,59657564196,59657564196,29828782098⟩,
   ⟨15012,30024,30024,30024,30024,15012⟩,
   ⟨23345,46691,46691,46691,46691,23345⟩,
   ⟨141486725878,282973451755,282973451755,282973451755,282973451755,141486725878⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨29828782098,59657564196,59657564196,59657564196,59657564196,29828782098⟩,
   ⟨15012,30024,30024,30024,30024,15012⟩,
   ⟨23345,46691,46691,46691,46691,23345⟩,
   ⟨141486725878,282973451755,282973451755,282973451755,282973451755,141486725878⟩], ?_⟩
  decide +kernel

theorem star64 : Certified 4 ⟨5000,8000,⟨0,0,0,0⟩,39241⟩ := by
  refine ⟨[⟨58790740766,117581481531,117581481531,117581481531,117581481531,58790740766⟩,
   ⟨15060,30119,30119,30119,30119,15060⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10642592597,21285185194,21285185194,21285185194,21285185194,10642592597⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨58790740766,117581481531,117581481531,117581481531,117581481531,58790740766⟩,
   ⟨15060,30119,30119,30119,30119,15060⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10642592597,21285185194,21285185194,21285185194,21285185194,10642592597⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10642592597,21285185194,21285185194,21285185194,21285185194,10642592597⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨15060,30119,30119,30119,30119,15060⟩,
   ⟨58790740766,117581481531,117581481531,117581481531,117581481531,58790740766⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10642592597,21285185194,21285185194,21285185194,21285185194,10642592597⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨15060,30119,30119,30119,30119,15060⟩,
   ⟨58790740766,117581481531,117581481531,117581481531,117581481531,58790740766⟩], ?_⟩
  decide +kernel

theorem star65 : Certified 4 ⟨1250000,2500000,⟨0,0,0,0⟩,11513879⟩ := by
  refine ⟨[⟨22658892600,45317785201,45317785201,45317785201,45317785201,22658892600⟩,
   ⟨13433,26866,26866,26866,26866,13433⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨3430280917,6860561834,6860561834,6860561834,6860561834,3430280917⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨22658892600,45317785201,45317785201,45317785201,45317785201,22658892600⟩,
   ⟨13433,26866,26866,26866,26866,13433⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨3430280917,6860561834,6860561834,6860561834,6860561834,3430280917⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨3430280917,6860561834,6860561834,6860561834,6860561834,3430280917⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13433,26866,26866,26866,26866,13433⟩,
   ⟨22658892600,45317785201,45317785201,45317785201,45317785201,22658892600⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨3430280917,6860561834,6860561834,6860561834,6860561834,3430280917⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13433,26866,26866,26866,26866,13433⟩,
   ⟨22658892600,45317785201,45317785201,45317785201,45317785201,22658892600⟩], ?_⟩
  decide +kernel

theorem star66 : Certified 4 ⟨1250000,3125000,⟨0,0,0,0⟩,13750001⟩ := by
  refine ⟨[⟨17647058583,35294117165,35294117165,35294117165,35294117165,17647058583⟩,
   ⟨11667,23333,23333,23333,23333,11667⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨2205882838,4411765675,4411765675,4411765675,4411765675,2205882838⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨17647058583,35294117165,35294117165,35294117165,35294117165,17647058583⟩,
   ⟨11667,23333,23333,23333,23333,11667⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨2205882838,4411765675,4411765675,4411765675,4411765675,2205882838⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨2205882838,4411765675,4411765675,4411765675,4411765675,2205882838⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11667,23333,23333,23333,23333,11667⟩,
   ⟨17647058583,35294117165,35294117165,35294117165,35294117165,17647058583⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨2205882838,4411765675,4411765675,4411765675,4411765675,2205882838⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11667,23333,23333,23333,23333,11667⟩,
   ⟨17647058583,35294117165,35294117165,35294117165,35294117165,17647058583⟩], ?_⟩
  decide +kernel

theorem star67 : Certified 4 ⟨1250000,4375000,⟨0,0,0,0⟩,18420129⟩ := by
  refine ⟨[⟨19665368960,39330737921,39330737921,39330737921,39330737921,19665368960⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1809466378,3618932755,3618932755,3618932755,3618932755,1809466378⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨19665368960,39330737921,39330737921,39330737921,39330737921,19665368960⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1809466378,3618932755,3618932755,3618932755,3618932755,1809466378⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1809466378,3618932755,3618932755,3618932755,3618932755,1809466378⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨19665368960,39330737921,39330737921,39330737921,39330737921,19665368960⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1809466378,3618932755,3618932755,3618932755,3618932755,1809466378⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨19665368960,39330737921,39330737921,39330737921,39330737921,19665368960⟩], ?_⟩
  decide +kernel

theorem star68 : Certified 4 ⟨1250000,6250000,⟨0,0,0,0⟩,25655219⟩ := by
  refine ⟨[⟨24631360922,49262721844,49262721844,49262721844,49262721844,24631360922⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1613892317,3227784634,3227784634,3227784634,3227784634,1613892317⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨24631360922,49262721844,49262721844,49262721844,49262721844,24631360922⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1613892317,3227784634,3227784634,3227784634,3227784634,1613892317⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1613892317,3227784634,3227784634,3227784634,3227784634,1613892317⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨24631360922,49262721844,49262721844,49262721844,49262721844,24631360922⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1613892317,3227784634,3227784634,3227784634,3227784634,1613892317⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨24631360922,49262721844,49262721844,49262721844,49262721844,24631360922⟩], ?_⟩
  decide +kernel

theorem star69 : Certified 4 ⟨1250000,10000000,⟨0,0,0,0⟩,40413813⟩ := by
  refine ⟨[⟨41519597598,83039195197,83039195197,83039195197,83039195197,41519597598⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1718133674,3436267348,3436267348,3436267348,3436267348,1718133674⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨41519597598,83039195197,83039195197,83039195197,83039195197,41519597598⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1718133674,3436267348,3436267348,3436267348,3436267348,1718133674⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1718133674,3436267348,3436267348,3436267348,3436267348,1718133674⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨41519597598,83039195197,83039195197,83039195197,83039195197,41519597598⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1718133674,3436267348,3436267348,3436267348,3436267348,1718133674⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨41519597598,83039195197,83039195197,83039195197,83039195197,41519597598⟩], ?_⟩
  decide +kernel

theorem star70 : Certified 4 ⟨250000,3750000,⟨0,0,0,0⟩,15044357⟩ := by
  refine ⟨[⟨1412250969757,2824501939514,2824501939514,2824501939514,2824501939514,1412250969757⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨31321606882,62643213764,62643213764,62643213764,62643213764,31321606882⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1412250969757,2824501939514,2824501939514,2824501939514,2824501939514,1412250969757⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨31321606882,62643213764,62643213764,62643213764,62643213764,31321606882⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨31321606883,62643213766,62643213766,62643213766,62643213766,31321606883⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1412250969732,2824501939464,2824501939464,2824501939464,2824501939464,1412250969732⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨31321606883,62643213766,62643213766,62643213766,62643213766,31321606883⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨1412250969732,2824501939464,2824501939464,2824501939464,2824501939464,1412250969732⟩], ?_⟩
  decide +kernel

theorem star71 : Certified 4 ⟨140625,140625,⟨500000,500000,500000,500000⟩,2138004⟩ := by
  refine ⟨[⟨21992,43983,43983,43983,43983,21992⟩,
   ⟨11490,22979,22979,22979,22979,11490⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨21992,43983,43983,43983,43983,21992⟩,
   ⟨11490,22979,22979,22979,22979,11490⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11490,22979,22979,22979,22979,11490⟩,
   ⟨21992,43983,43983,43983,43983,21992⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11490,22979,22979,22979,22979,11490⟩,
   ⟨21992,43983,43983,43983,43983,21992⟩], ?_⟩
  decide +kernel

theorem star72 : Certified 4 ⟨33750000,33750000,⟨115870879,115870879,115870879,0⟩,476503614⟩ := by
  refine ⟨[⟨27674,55347,55347,55347,55347,27674⟩,
   ⟨13328,26655,26655,26655,26655,13328⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨18598,37195,37195,37195,37195,18598⟩,
   ⟨12012,24025,24025,24025,24025,12012⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨12012,24025,24025,24025,24025,12012⟩,
   ⟨18598,37195,37195,37195,37195,18598⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13328,26655,26655,26655,26655,13328⟩,
   ⟨27674,55347,55347,55347,55347,27674⟩], ?_⟩
  decide +kernel

theorem star73 : Certified 4 ⟨11250000,11250000,⟨57935437,57935437,0,0⟩,171359172⟩ := by
  refine ⟨[⟨3869510,7739019,7739019,7739019,7739019,3869510⟩,
   ⟨23872,47744,47744,47744,47744,23872⟩,
   ⟨10137,20275,20275,20275,20275,10137⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨449690,899379,899379,899379,899379,449690⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨449690,899379,899379,899379,899379,449690⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10137,20275,20275,20275,20275,10137⟩,
   ⟨23872,47744,47744,47744,47744,23872⟩,
   ⟨3869510,7739019,7739019,7739019,7739019,3869510⟩], ?_⟩
  decide +kernel

theorem star74 : Certified 4 ⟨11250000,11250000,⟨58712907,57161491,2,0⟩,171370692⟩ := by
  refine ⟨[⟨6111517,12223035,12223035,12223035,12223035,6111517⟩,
   ⟨24336,48673,48673,48673,48673,24336⟩,
   ⟨10427,20855,20855,20855,20855,10427⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨95466,190933,190933,190933,190933,95466⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨709863,1419726,1419726,1419726,1419726,709863⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨709863,1419726,1419726,1419726,1419726,709863⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨95466,190933,190933,190933,190933,95466⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10427,20855,20855,20855,20855,10427⟩,
   ⟨24336,48673,48673,48673,48673,24336⟩,
   ⟨6111517,12223035,12223035,12223035,12223035,6111517⟩], ?_⟩
  decide +kernel

theorem star75 : Certified 4 ⟨78750000,78750000,⟨420802928,389764404,1178173,1178194⟩,1200372894⟩ := by
  refine ⟨[⟨4996648,9993296,9993296,9993296,9993296,4996648⟩,
   ⟨25066,50131,50131,50131,50131,25066⟩,
   ⟨10975,21950,21950,21950,21950,10975⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨221162,442324,442324,442324,442324,221162⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨581151,1162302,1162302,1162302,1162302,581151⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨581151,1162302,1162302,1162302,1162302,581151⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨221162,442324,442324,442324,442324,221162⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10975,21950,21950,21950,21950,10975⟩,
   ⟨25066,50131,50131,50131,50131,25066⟩,
   ⟨4996648,9993296,9993296,9993296,9993296,4996648⟩], ?_⟩
  decide +kernel

theorem star76 : Certified 4 ⟨78750000,78750000,⟨420358491,389320016,1467633,0⟩,1199484090⟩ := by
  refine ⟨[⟨5024876,10049753,10049753,10049753,10049753,5024876⟩,
   ⟨25066,50131,50131,50131,50131,25066⟩,
   ⟨10975,21950,21950,21950,21950,10975⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨222405,444809,444809,444809,444809,222405⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨584442,1168883,1168883,1168883,1168883,584442⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨584442,1168883,1168883,1168883,1168883,584442⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨222405,444809,444809,444809,444809,222405⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10975,21950,21950,21950,21950,10975⟩,
   ⟨25066,50131,50131,50131,50131,25066⟩,
   ⟨5024876,10049753,10049753,10049753,10049753,5024876⟩], ?_⟩
  decide +kernel

theorem star77 : Certified 4 ⟨33750000,33750000,⟨184597078,162335571,1485715,1485721⟩,515117610⟩ := by
  refine ⟨[⟨4774533,9549066,9549066,9549066,9549066,4774533⟩,
   ⟨25675,51351,51351,51351,51351,25675⟩,
   ⟨11564,23129,23129,23129,23129,11564⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨351686,703371,703371,703371,703371,351686⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨556578,1113157,1113157,1113157,1113157,556578⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨556578,1113157,1113157,1113157,1113157,556578⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨351686,703371,703371,703371,703371,351686⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11564,23129,23129,23129,23129,11564⟩,
   ⟨25675,51351,51351,51351,51351,25675⟩,
   ⟨4774533,9549066,9549066,9549066,9549066,4774533⟩], ?_⟩
  decide +kernel

theorem star78 : Certified 4 ⟨33750000,33750000,⟨184023367,161762064,1825277,0⟩,513970650⟩ := by
  refine ⟨[⟨4841732,9683464,9683464,9683464,9683464,4841732⟩,
   ⟨25675,51350,51350,51350,51350,25675⟩,
   ⟨11564,23128,23128,23128,23128,11564⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨356616,713232,713232,713232,713232,356616⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨564436,1128872,1128872,1128872,1128872,564436⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨564436,1128872,1128872,1128872,1128872,564436⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨356616,713232,713232,713232,713232,356616⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11564,23128,23128,23128,23128,11564⟩,
   ⟨25675,51350,51350,51350,51350,25675⟩,
   ⟨4841732,9683464,9683464,9683464,9683464,4841732⟩], ?_⟩
  decide +kernel

theorem star79 : Certified 4 ⟨11250000,11250000,⟨63098411,52265028,1092937,1092937⟩,172101024⟩ := by
  refine ⟨[⟨2957178,5914355,5914355,5914355,5914355,2957178⟩,
   ⟨26165,52330,52330,52330,52330,26165⟩,
   ⟨12254,24508,24508,24508,24508,12254⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨315997,631993,631993,631993,631993,315997⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨346381,692762,692762,692762,692762,346381⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨346381,692762,692762,692762,692762,346381⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨315997,631993,631993,631993,631993,315997⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨12254,24508,24508,24508,24508,12254⟩,
   ⟨26165,52330,52330,52330,52330,26165⟩,
   ⟨2957178,5914355,5914355,5914355,5914355,2957178⟩], ?_⟩
  decide +kernel

theorem star80 : Certified 4 ⟨11250000,11250000,⟨62663899,51830854,1319424,0⟩,171232830⟩ := by
  refine ⟨[⟨3036190,6072379,6072379,6072379,6072379,3036190⟩,
   ⟨26165,52329,52329,52329,52329,26165⟩,
   ⟨12254,24507,24507,24507,24507,12254⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨324398,648797,648797,648797,648797,324398⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨355692,711385,711385,711385,711385,355692⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨355692,711385,711385,711385,711385,355692⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨324398,648797,648797,648797,648797,324398⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨12254,24507,24507,24507,24507,12254⟩,
   ⟨26165,52329,52329,52329,52329,26165⟩,
   ⟨3036190,6072379,6072379,6072379,6072379,3036190⟩], ?_⟩
  decide +kernel

theorem star81 : Certified 4 ⟨11250000,11250000,⟨64802097,50101489,2060225,2060225⟩,172723554⟩ := by
  refine ⟨[⟨1490873,2981745,2981745,2981745,2981745,1490873⟩,
   ⟨26458,52917,52917,52917,52917,26458⟩,
   ⟨13045,26090,26090,26090,26090,13045⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨214251,428501,428501,428501,428501,214251⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨176120,352241,352241,352241,352241,176120⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨176120,352241,352241,352241,352241,176120⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨214251,428501,428501,428501,428501,214251⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13045,26090,26090,26090,26090,13045⟩,
   ⟨26458,52917,52917,52917,52917,26458⟩,
   ⟨1490873,2981745,2981745,2981745,2981745,1490873⟩], ?_⟩
  decide +kernel

theorem star82 : Certified 4 ⟨11250000,11250000,⟨63951465,49252282,2431008,0⟩,171025416⟩ := by
  refine ⟨[⟨1563565,3127129,3127129,3127129,3127129,1563565⟩,
   ⟨26457,52913,52913,52913,52913,26457⟩,
   ⟨13044,26088,26088,26088,26088,13044⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨224618,449236,449236,449236,449236,224618⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨184814,369629,369629,369629,369629,184814⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨184814,369629,369629,369629,369629,184814⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨224618,449236,449236,449236,449236,224618⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13044,26088,26088,26088,26088,13044⟩,
   ⟨26457,52913,52913,52913,52913,26457⟩,
   ⟨1563565,3127129,3127129,3127129,3127129,1563565⟩], ?_⟩
  decide +kernel

theorem star83 : Certified 4 ⟨11250000,11250000,⟨66311450,47968087,3335275,3335281⟩,173487510⟩ := by
  refine ⟨[⟨657163,1314325,1314325,1314325,1314325,657163⟩,
   ⟨26489,52978,52978,52978,52978,26489⟩,
   ⟨13765,27530,27530,27530,27530,13765⟩,
   ⟨10077,20155,20155,20155,20155,10077⟩,
   ⟨116758,233515,233515,233515,233515,116758⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨78697,157394,157394,157394,157394,78697⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨78697,157394,157394,157394,157394,78697⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨116758,233515,233515,233515,233515,116758⟩,
   ⟨10077,20155,20155,20155,20155,10077⟩,
   ⟨13765,27530,27530,27530,27530,13765⟩,
   ⟨26489,52978,52978,52978,52978,26489⟩,
   ⟨657163,1314325,1314325,1314325,1314325,657163⟩], ?_⟩
  decide +kernel

theorem star84 : Certified 4 ⟨11250000,11250000,⟨64915966,46598083,3700956,0⟩,170706258⟩ := by
  refine ⟨[⟨710654,1421309,1421309,1421309,1421309,710654⟩,
   ⟨26490,52980,52980,52980,52980,26490⟩,
   ⟨13762,27523,27523,27523,27523,13762⟩,
   ⟨10071,20143,20143,20143,20143,10071⟩,
   ⟨126019,252038,252038,252038,252038,126019⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨85165,170330,170330,170330,170330,85165⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨85165,170330,170330,170330,170330,85165⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨126019,252038,252038,252038,252038,126019⟩,
   ⟨10071,20143,20143,20143,20143,10071⟩,
   ⟨13762,27523,27523,27523,27523,13762⟩,
   ⟨26490,52980,52980,52980,52980,26490⟩,
   ⟨710654,1421309,1421309,1421309,1421309,710654⟩], ?_⟩
  decide +kernel

theorem star85 : Certified 4 ⟨45000000,45000000,⟨268825023,182176519,17907271,18987215⟩,694143720⟩ := by
  refine ⟨[⟨374620,749239,749239,749239,749239,374620⟩,
   ⟨26807,53614,53614,53614,53614,26807⟩,
   ⟨14378,28755,28755,28755,28755,14378⟩,
   ⟨11025,22049,22049,22049,22049,11025⟩,
   ⟨77776,155552,155552,155552,155552,77776⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨45737,91473,91473,91473,91473,45737⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨45737,91473,91473,91473,91473,45737⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨77776,155552,155552,155552,155552,77776⟩,
   ⟨11025,22049,22049,22049,22049,11025⟩,
   ⟨14378,28755,28755,28755,28755,14378⟩,
   ⟨26807,53614,53614,53614,53614,26807⟩,
   ⟨374620,749239,749239,749239,749239,374620⟩], ?_⟩
  decide +kernel

theorem star86 : Certified 4 ⟨45000000,45000000,⟨261486367,176762419,23340658,0⟩,680677992⟩ := by
  refine ⟨[⟨417458,834915,834915,834915,834915,417458⟩,
   ⟨26706,53411,53411,53411,53411,26706⟩,
   ⟨14267,28534,28534,28534,28534,14267⟩,
   ⟨10867,21735,21735,21735,21735,10867⟩,
   ⟨84792,169584,169584,169584,169584,84792⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨51188,102376,102376,102376,102376,51188⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨51188,102376,102376,102376,102376,51188⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨84792,169584,169584,169584,169584,84792⟩,
   ⟨10867,21735,21735,21735,21735,10867⟩,
   ⟨14267,28534,28534,28534,28534,14267⟩,
   ⟨26706,53411,53411,53411,53411,26706⟩,
   ⟨417458,834915,834915,834915,834915,417458⟩], ?_⟩
  decide +kernel

theorem star87 : Certified 4 ⟨67500000,67500000,⟨404345355,259527589,37144294,38829520⟩,1038107340⟩ := by
  refine ⟨[⟨222978,445955,445955,445955,445955,222978⟩,
   ⟨26776,53552,53552,53552,53552,26776⟩,
   ⟨14711,29422,29422,29422,29422,14711⟩,
   ⟨11605,23211,23211,23211,23211,11605⟩,
   ⟨51171,102342,102342,102342,102342,51171⟩,
   ⟨10054,20108,20108,20108,20108,10054⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨28068,56135,56135,56135,56135,28068⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨28068,56135,56135,56135,56135,28068⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10054,20108,20108,20108,20108,10054⟩,
   ⟨51171,102342,102342,102342,102342,51171⟩,
   ⟨11605,23211,23211,23211,23211,11605⟩,
   ⟨14711,29422,29422,29422,29422,14711⟩,
   ⟨26776,53552,53552,53552,53552,26776⟩,
   ⟨222978,445955,445955,445955,445955,222978⟩], ?_⟩
  decide +kernel

theorem star88 : Certified 4 ⟨67500000,67500000,⟨394027965,248329651,49292312,0⟩,1016813088⟩ := by
  refine ⟨[⟨259440,518880,518880,518880,518880,259440⟩,
   ⟨26996,53992,53992,53992,53992,26996⟩,
   ⟨14754,29507,29507,29507,29507,14754⟩,
   ⟨11938,23877,23877,23877,23877,11938⟩,
   ⟨59702,119403,119403,119403,119403,59702⟩,
   ⟨10917,21833,21833,21833,21833,10917⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨32827,65654,65654,65654,65654,32827⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨32827,65654,65654,65654,65654,32827⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10917,21833,21833,21833,21833,10917⟩,
   ⟨59702,119403,119403,119403,119403,59702⟩,
   ⟨11938,23877,23877,23877,23877,11938⟩,
   ⟨14754,29507,29507,29507,29507,14754⟩,
   ⟨26996,53992,53992,53992,53992,26996⟩,
   ⟨259440,518880,518880,518880,518880,259440⟩], ?_⟩
  decide +kernel

theorem star89 : Certified 4 ⟨22500000,22500000,⟨150610653,42773251,42773251,42773251⟩,363255768⟩ := by
  refine ⟨[⟨60312,120625,120625,120625,120625,60312⟩,
   ⟨38023,76046,76046,76046,76046,38023⟩,
   ⟨31763,63526,63526,63526,63526,31763⟩,
   ⟨25502,51005,51005,51005,51005,25502⟩,
   ⟨25893,51787,51787,51787,51787,25893⟩,
   ⟨25654,51307,51307,51307,51307,25654⟩,
   ⟨19393,38786,38786,38786,38786,19393⟩,
   ⟨13133,26266,26266,26266,26266,13133⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨13133,26266,26266,26266,26266,13133⟩,
   ⟨19393,38786,38786,38786,38786,19393⟩,
   ⟨25654,51307,51307,51307,51307,25654⟩,
   ⟨25893,51787,51787,51787,51787,25893⟩,
   ⟨25502,51005,51005,51005,51005,25502⟩,
   ⟨31763,63526,63526,63526,63526,31763⟩,
   ⟨38023,76046,76046,76046,76046,38023⟩,
   ⟨60312,120625,120625,120625,120625,60312⟩], ?_⟩
  decide +kernel

theorem star90 : Certified 4 ⟨45000000,45000000,⟨277626970,92928261,92928261,0⟩,685599336⟩ := by
  refine ⟨[⟨107675,215349,215349,215349,215349,107675⟩,
   ⟨47931,95862,95862,95862,95862,47931⟩,
   ⟨36012,72025,72025,72025,72025,36012⟩,
   ⟨29411,58822,58822,58822,58822,29411⟩,
   ⟨41082,82164,82164,82164,82164,41082⟩,
   ⟨28999,57999,57999,57999,57999,28999⟩,
   ⟨23578,47156,47156,47156,47156,23578⟩,
   ⟨18164,36329,36329,36329,36329,18164⟩,
   ⟨18064,36128,36128,36128,36128,18064⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨18064,36128,36128,36128,36128,18064⟩,
   ⟨18164,36329,36329,36329,36329,18164⟩,
   ⟨23578,47156,47156,47156,47156,23578⟩,
   ⟨28999,57999,57999,57999,57999,28999⟩,
   ⟨41082,82164,82164,82164,82164,41082⟩,
   ⟨29411,58822,58822,58822,58822,29411⟩,
   ⟨36012,72025,72025,72025,72025,36012⟩,
   ⟨47931,95862,95862,95862,95862,47931⟩,
   ⟨107675,215349,215349,215349,215349,107675⟩], ?_⟩
  decide +kernel

theorem star91 : Certified 4 ⟨22500000,22500000,⟨136345713,80846509,16890154,17399580⟩,346798152⟩ := by
  refine ⟨[⟨136050,272101,272101,272101,272101,136050⟩,
   ⟨27023,54046,54046,54046,54046,27023⟩,
   ⟨15181,30362,30362,30362,30362,15181⟩,
   ⟨12817,25633,25633,25633,25633,12817⟩,
   ⟨35407,70815,70815,70815,70815,35407⟩,
   ⟨11402,22804,22804,22804,22804,11402⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨17768,35537,35537,35537,35537,17768⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨17768,35537,35537,35537,35537,17768⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨11402,22804,22804,22804,22804,11402⟩,
   ⟨35407,70815,70815,70815,70815,35407⟩,
   ⟨12817,25633,25633,25633,25633,12817⟩,
   ⟨15181,30362,30362,30362,30362,15181⟩,
   ⟨27023,54046,54046,54046,54046,27023⟩,
   ⟨136050,272101,272101,272101,272101,136050⟩], ?_⟩
  decide +kernel

theorem star92 : Certified 4 ⟨22500000,22500000,⟨129739475,73485655,18619046,0⟩,333182808⟩ := by
  refine ⟨[⟨160466,320932,320932,320932,320932,160466⟩,
   ⟨27335,54670,54670,54670,54670,27335⟩,
   ⟨15264,30528,30528,30528,30528,15264⟩,
   ⟨13285,26570,26570,26570,26570,13285⟩,
   ⟨42062,84124,84124,84124,84124,42062⟩,
   ⟨12480,24959,24959,24959,24959,12480⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨21226,42452,42452,42452,42452,21226⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨21226,42452,42452,42452,42452,21226⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨10000,20000,20000,20000,20000,10000⟩,
   ⟨12480,24959,24959,24959,24959,12480⟩,
   ⟨42062,84124,84124,84124,84124,42062⟩,
   ⟨13285,26570,26570,26570,26570,13285⟩,
   ⟨15264,30528,30528,30528,30528,15264⟩,
   ⟨27335,54670,54670,54670,54670,27335⟩,
   ⟨160466,320932,320932,320932,320932,160466⟩], ?_⟩
  decide +kernel


theorem support0 (x : Tree) : x.h ≤ x.e * 1 + (31680247/160000000) := by
  have a := certified star0 x.ho
  have b := certified star31 x.ht
  have c := certified star62 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/8000000)*a + (3/80000000)*b + (9/160000000)*c


theorem support1 (x : Tree) : x.h ≤ x.e * (13/10) + (26460373/160000000) := by
  have a := certified star1 x.ho
  have b := certified star32 x.ht
  have c := certified star63 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/40000000)*a + (3/16000000)*b + (9/160000000)*c


theorem support2 (x : Tree) : x.h ≤ x.e * (8/5) + (22577421/160000000) := by
  have a := certified star2 x.ho
  have b := certified star33 x.ht
  have c := certified star64 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/160000000)*a + (3/16000000)*b + (9/640000)*c


theorem support3 (x : Tree) : x.h ≤ x.e * 2 + (9389989/80000000) := by
  have a := certified star3 x.ho
  have b := certified star34 x.ht
  have c := certified star65 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/32000000)*a + (3/40000000)*b + (9/160000000)*c


theorem support4 (x : Tree) : x.h ≤ x.e * (5/2) + (15444697/160000000) := by
  have a := certified star4 x.ho
  have b := certified star35 x.ht
  have c := certified star66 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/16000000)*a + (3/80000000)*b + (9/160000000)*c


theorem support5 (x : Tree) : x.h ≤ x.e * (7/2) + (11324247/160000000) := by
  have a := certified star5 x.ho
  have b := certified star36 x.ht
  have c := certified star67 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/80000000)*a + (3/20000000)*b + (9/160000000)*c


theorem support6 (x : Tree) : x.h ≤ x.e * 5 + (2011359/40000000) := by
  have a := certified star6 x.ho
  have b := certified star37 x.ht
  have c := certified star68 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/160000000)*a + (3/40000000)*b + (9/160000000)*c


theorem support7 (x : Tree) : x.h ≤ x.e * 8 + (2536997/80000000) := by
  have a := certified star7 x.ho
  have b := certified star38 x.ht
  have c := certified star69 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/160000000)*a + (3/16000000)*b + (9/160000000)*c


theorem support8 (x : Tree) : x.h ≤ x.e * 15 + (1358803/80000000) := by
  have a := certified star8 x.ho
  have b := certified star39 x.ht
  have c := certified star70 x.hf
  simp only [Star.eval,linear] at a b c
  unfold Tree.h Tree.e
  norm_num at a b c
  linear_combination (1/160000000)*a + (3/40000000)*b + (9/32000000)*c


theorem vertex0 (x : Shared) : score x (1/2) 0 0 ≤ 10502/10000 := by
  have a := certified star9 x.ho
  have b := certified star40 x.ht
  have c := certified star71 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/32000000)*a + (3/10000000)*b + (1/4000000)*c


theorem vertex1 (x : Shared) : score x (1/3) 0 (1/3) ≤ 10502/10000 := by
  have a := certified star10 x.ho
  have b := certified star41 x.ht
  have c := certified star72 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/960000000)*c


theorem vertex2 (x : Shared) : score x 0 0 0 ≤ 10502/10000 := by
  have a := certified star11 x.ho
  have b := certified star42 x.ht
  have c := certified star73 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/20000000)*b + (1/320000000)*c


theorem vertex3 (x : Shared) : score x 0 (1358803/80000000) 0 ≤ 10502/10000 := by
  have a := certified star12 x.ho
  have b := certified star43 x.ht
  have c := certified star74 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/160000000)*a + (3/160000000)*b + (1/320000000)*c


theorem vertex4 (x : Shared) : score x (589097/280000000) (27184531/560000000) 0 ≤ 10502/10000 := by
  have a := certified star13 x.ho
  have b := certified star44 x.ht
  have c := certified star75 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/2240000000)*c


theorem vertex5 (x : Shared) : score x (589097/280000000) (27184531/560000000) (589097/280000000) ≤ 10502/10000 := by
  have a := certified star14 x.ho
  have b := certified star45 x.ht
  have c := certified star76 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/2240000000)*c


theorem vertex6 (x : Shared) : score x (1485721/240000000) (19496759/240000000) 0 ≤ 10502/10000 := by
  have a := certified star15 x.ho
  have b := certified star46 x.ht
  have c := certified star77 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/960000000)*c


theorem vertex7 (x : Shared) : score x (1485721/240000000) (19496759/240000000) (1485721/240000000) ≤ 10502/10000 := by
  have a := certified star16 x.ho
  have b := certified star47 x.ht
  have c := certified star78 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/960000000)*c


theorem vertex8 (x : Shared) : score x (1092937/80000000) (9487403/80000000) 0 ≤ 10502/10000 := by
  have a := certified star17 x.ho
  have b := certified star48 x.ht
  have c := certified star79 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/80000000)*b + (1/320000000)*c


theorem vertex9 (x : Shared) : score x (1092937/80000000) (9487403/80000000) (1092937/80000000) ≤ 10502/10000 := by
  have a := certified star18 x.ho
  have b := certified star49 x.ht
  have c := certified star80 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/80000000)*b + (1/320000000)*c


theorem vertex10 (x : Shared) : score x (82409/3200000) (12872911/80000000) 0 ≤ 10502/10000 := by
  have a := certified star19 x.ho
  have b := certified star50 x.ht
  have c := certified star81 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/320000000)*c


theorem vertex11 (x : Shared) : score x (82409/3200000) (12872911/80000000) (82409/3200000) ≤ 10502/10000 := by
  have a := certified star20 x.ho
  have b := certified star51 x.ht
  have c := certified star82 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/320000000)*c


theorem vertex12 (x : Shared) : score x (3335281/80000000) (16060551/80000000) 0 ≤ 10502/10000 := by
  have a := certified star21 x.ho
  have b := certified star52 x.ht
  have c := certified star83 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/320000000)*c


theorem vertex13 (x : Shared) : score x (3335281/80000000) (16060551/80000000) (3335281/80000000) ≤ 10502/10000 := by
  have a := certified star22 x.ho
  have b := certified star53 x.ht
  have c := certified star84 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/320000000)*c


theorem vertex14 (x : Shared) : score x (3797443/64000000) (37767193/160000000) 0 ≤ 10502/10000 := by
  have a := certified star23 x.ho
  have b := certified star54 x.ht
  have c := certified star85 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/1280000000)*c


theorem vertex15 (x : Shared) : score x (3797443/64000000) (37767193/160000000) (3797443/64000000) ≤ 10502/10000 := by
  have a := certified star24 x.ho
  have b := certified star55 x.ht
  have c := certified star86 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/1280000000)*c


theorem vertex16 (x : Shared) : score x (485369/6000000) (25971899/96000000) 0 ≤ 10502/10000 := by
  have a := certified star25 x.ho
  have b := certified star56 x.ht
  have c := certified star87 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/1920000000)*c


theorem vertex17 (x : Shared) : score x (485369/6000000) (25971899/96000000) (485369/6000000) ≤ 10502/10000 := by
  have a := certified star26 x.ho
  have b := certified star57 x.ht
  have c := certified star88 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/1920000000)*c


theorem vertex18 (x : Shared) : score x (42773251/160000000) (37226749/80000000) 0 ≤ 10502/10000 := by
  have a := certified star27 x.ho
  have b := certified star58 x.ht
  have c := certified star89 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/640000000)*c


theorem vertex19 (x : Shared) : score x (128319753/640000000) (255040741/640000000) (128319753/640000000) ≤ 10502/10000 := by
  have a := certified star28 x.ho
  have b := certified star59 x.ht
  have c := certified star90 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/80000000)*b + (1/1280000000)*c


theorem vertex20 (x : Shared) : score x (869979/8000000) (49079827/160000000) 0 ≤ 10502/10000 := by
  have a := certified star29 x.ho
  have b := certified star60 x.ht
  have c := certified star91 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/640000000)*c


theorem vertex21 (x : Shared) : score x (869979/8000000) (49079827/160000000) (869979/8000000) ≤ 10502/10000 := by
  have a := certified star30 x.ho
  have b := certified star61 x.ht
  have c := certified star92 x.hf
  simp only [Star.eval,linear] at a b c
  rw [x.eq1] at a
  rw [x.eq2] at b
  unfold score Tree.bell Tree.e Tree.h linear
  norm_num at a b c
  linear_combination (1/320000000)*a + (3/160000000)*b + (1/640000000)*c

/-- Upper support over the whole ordered spectrum. Split on signs and
the order of the two slopes, then interpolate only along exposed edges. -/
theorem cover (D C A B e h y : ℝ)
    (eh : 0 ≤ e) (hh : 0 ≤ h) (yh : 0 ≤ y) (ye : y ≤ e)
    (hy : h+y ≤ 1-2*e)
    (l0 : h ≤ e * 1 + (31680247/160000000))
    (l1 : h ≤ e * (13/10) + (26460373/160000000))
    (l2 : h ≤ e * (8/5) + (22577421/160000000))
    (l3 : h ≤ e * 2 + (9389989/80000000))
    (l4 : h ≤ e * (5/2) + (15444697/160000000))
    (l5 : h ≤ e * (7/2) + (11324247/160000000))
    (l6 : h ≤ e * 5 + (2011359/40000000))
    (l7 : h ≤ e * 8 + (2536997/80000000))
    (l8 : h ≤ e * 15 + (1358803/80000000))
    (p0 : D + (1/2)*C + 0*A + 0*B ≤ 10502/10000)
    (p1 : D + (1/3)*C + 0*A + (1/3)*B ≤ 10502/10000)
    (p2 : D + 0*C + 0*A + 0*B ≤ 10502/10000)
    (p3 : D + 0*C + (1358803/80000000)*A + 0*B ≤ 10502/10000)
    (p4 : D + (589097/280000000)*C + (27184531/560000000)*A + 0*B ≤ 10502/10000)
    (p5 : D + (589097/280000000)*C + (27184531/560000000)*A + (589097/280000000)*B ≤ 10502/10000)
    (p6 : D + (1485721/240000000)*C + (19496759/240000000)*A + 0*B ≤ 10502/10000)
    (p7 : D + (1485721/240000000)*C + (19496759/240000000)*A + (1485721/240000000)*B ≤ 10502/10000)
    (p8 : D + (1092937/80000000)*C + (9487403/80000000)*A + 0*B ≤ 10502/10000)
    (p9 : D + (1092937/80000000)*C + (9487403/80000000)*A + (1092937/80000000)*B ≤ 10502/10000)
    (p10 : D + (82409/3200000)*C + (12872911/80000000)*A + 0*B ≤ 10502/10000)
    (p11 : D + (82409/3200000)*C + (12872911/80000000)*A + (82409/3200000)*B ≤ 10502/10000)
    (p12 : D + (3335281/80000000)*C + (16060551/80000000)*A + 0*B ≤ 10502/10000)
    (p13 : D + (3335281/80000000)*C + (16060551/80000000)*A + (3335281/80000000)*B ≤ 10502/10000)
    (p14 : D + (3797443/64000000)*C + (37767193/160000000)*A + 0*B ≤ 10502/10000)
    (p15 : D + (3797443/64000000)*C + (37767193/160000000)*A + (3797443/64000000)*B ≤ 10502/10000)
    (p16 : D + (485369/6000000)*C + (25971899/96000000)*A + 0*B ≤ 10502/10000)
    (p17 : D + (485369/6000000)*C + (25971899/96000000)*A + (485369/6000000)*B ≤ 10502/10000)
    (p18 : D + (42773251/160000000)*C + (37226749/80000000)*A + 0*B ≤ 10502/10000)
    (p19 : D + (128319753/640000000)*C + (255040741/640000000)*A + (128319753/640000000)*B ≤ 10502/10000)
    (p20 : D + (869979/8000000)*C + (49079827/160000000)*A + 0*B ≤ 10502/10000)
    (p21 : D + (869979/8000000)*C + (49079827/160000000)*A + (869979/8000000)*B ≤ 10502/10000) :
    D+e*C+h*A+y*B ≤ 10502/10000 := by
  have e2 : e ≤ 1/2 := by linarith only [hy,hh,yh]
  have hu : h ≤ 1-2*e := by linarith only [hy,yh]
  have yu : y ≤ 1-2*e := by linarith only [hy,hh]
  rcases le_total A 0 with an|ap
  · have na := neg_nonneg.mpr an
    rcases le_total B 0 with bn|bp
    · have nb := neg_nonneg.mpr bn
      refine between (k:=0) (b:=0) (j:=0) (v:=0) eh e2 ?_ ?_ ?_
      · linear_combination p2
      · linear_combination p0
      · linear_combination (-A)*hh + (-B)*yh
    · rcases le_total e (1/3) with mid|mid
      · refine between (k:=0) (b:=0) (j:=1) (v:=0) eh mid ?_ ?_ ?_
        · linear_combination p2
        · linear_combination p1
        · linear_combination (-A)*hh + B*ye
      · refine between (k:=0) (b:=0) (j:=-2) (v:=1) mid e2 ?_ ?_ ?_
        · linear_combination p1
        · linear_combination p0
        · linear_combination (-A)*hh + B*yu
  rcases le_total B 0 with bn|bp
  · have nb := neg_nonneg.mpr bn
    rcases le_total e (589097/280000000) with end4|start4
    · refine between (k:=15) (b:=(1358803/80000000)) (j:=0) (v:=0) eh end4 ?_ ?_ ?_
      · linear_combination p3
      · linear_combination p4
      · linear_combination A*l8 + (-B)*yh
    rcases le_total e (1485721/240000000) with end6|start6
    · refine between (k:=8) (b:=(2536997/80000000)) (j:=0) (v:=0) start4 end6 ?_ ?_ ?_
      · linear_combination p4
      · linear_combination p6
      · linear_combination A*l7 + (-B)*yh
    rcases le_total e (1092937/80000000) with end8|start8
    · refine between (k:=5) (b:=(2011359/40000000)) (j:=0) (v:=0) start6 end8 ?_ ?_ ?_
      · linear_combination p6
      · linear_combination p8
      · linear_combination A*l6 + (-B)*yh
    rcases le_total e (82409/3200000) with end10|start10
    · refine between (k:=(7/2)) (b:=(11324247/160000000)) (j:=0) (v:=0) start8 end10 ?_ ?_ ?_
      · linear_combination p8
      · linear_combination p10
      · linear_combination A*l5 + (-B)*yh
    rcases le_total e (3335281/80000000) with end12|start12
    · refine between (k:=(5/2)) (b:=(15444697/160000000)) (j:=0) (v:=0) start10 end12 ?_ ?_ ?_
      · linear_combination p10
      · linear_combination p12
      · linear_combination A*l4 + (-B)*yh
    rcases le_total e (3797443/64000000) with end14|start14
    · refine between (k:=2) (b:=(9389989/80000000)) (j:=0) (v:=0) start12 end14 ?_ ?_ ?_
      · linear_combination p12
      · linear_combination p14
      · linear_combination A*l3 + (-B)*yh
    rcases le_total e (485369/6000000) with end16|start16
    · refine between (k:=(8/5)) (b:=(22577421/160000000)) (j:=0) (v:=0) start14 end16 ?_ ?_ ?_
      · linear_combination p14
      · linear_combination p16
      · linear_combination A*l2 + (-B)*yh
    rcases le_total e (869979/8000000) with end20|start20
    · refine between (k:=(13/10)) (b:=(26460373/160000000)) (j:=0) (v:=0) start16 end20 ?_ ?_ ?_
      · linear_combination p16
      · linear_combination p20
      · linear_combination A*l1 + (-B)*yh
    rcases le_total e (42773251/160000000) with end18|start18
    · refine between (k:=1) (b:=(31680247/160000000)) (j:=0) (v:=0) start20 end18 ?_ ?_ ?_
      · linear_combination p20
      · linear_combination p18
      · linear_combination A*l0 + (-B)*yh
    refine between (k:=-2) (b:=1) (j:=0) (v:=0) start18 e2 ?_ ?_ ?_
    · linear_combination p18
    · linear_combination p0
    · linear_combination A*hu + (-B)*yh
  · rcases le_total e (589097/280000000) with end5|start5
    · refine between (k:=15) (b:=(1358803/80000000)) (j:=1) (v:=0) eh end5 ?_ ?_ ?_
      · linear_combination p3
      · linear_combination p5
      · linear_combination A*l8 + B*ye
    rcases le_total e (1485721/240000000) with end7|start7
    · refine between (k:=8) (b:=(2536997/80000000)) (j:=1) (v:=0) start5 end7 ?_ ?_ ?_
      · linear_combination p5
      · linear_combination p7
      · linear_combination A*l7 + B*ye
    rcases le_total e (1092937/80000000) with end9|start9
    · refine between (k:=5) (b:=(2011359/40000000)) (j:=1) (v:=0) start7 end9 ?_ ?_ ?_
      · linear_combination p7
      · linear_combination p9
      · linear_combination A*l6 + B*ye
    rcases le_total e (82409/3200000) with end11|start11
    · refine between (k:=(7/2)) (b:=(11324247/160000000)) (j:=1) (v:=0) start9 end11 ?_ ?_ ?_
      · linear_combination p9
      · linear_combination p11
      · linear_combination A*l5 + B*ye
    rcases le_total e (3335281/80000000) with end13|start13
    · refine between (k:=(5/2)) (b:=(15444697/160000000)) (j:=1) (v:=0) start11 end13 ?_ ?_ ?_
      · linear_combination p11
      · linear_combination p13
      · linear_combination A*l4 + B*ye
    rcases le_total e (3797443/64000000) with end15|start15
    · refine between (k:=2) (b:=(9389989/80000000)) (j:=1) (v:=0) start13 end15 ?_ ?_ ?_
      · linear_combination p13
      · linear_combination p15
      · linear_combination A*l3 + B*ye
    rcases le_total e (485369/6000000) with end17|start17
    · refine between (k:=(8/5)) (b:=(22577421/160000000)) (j:=1) (v:=0) start15 end17 ?_ ?_ ?_
      · linear_combination p15
      · linear_combination p17
      · linear_combination A*l2 + B*ye
    rcases le_total e (869979/8000000) with end21|start21
    · refine between (k:=(13/10)) (b:=(26460373/160000000)) (j:=1) (v:=0) start17 end21 ?_ ?_ ?_
      · linear_combination p17
      · linear_combination p21
      · linear_combination A*l1 + B*ye
    rcases le_total e (128319753/640000000) with end19|start19
    · refine between (k:=1) (b:=(31680247/160000000)) (j:=1) (v:=0) start21 end19 ?_ ?_ ?_
      · linear_combination p21
      · linear_combination p19
      · linear_combination A*l0 + B*ye
    rcases le_total B A with ba|ab
    · have sub := sub_nonneg.mpr ba
      rcases le_total e (42773251/160000000) with end18|start18
      · refine between (k:=1) (b:=(31680247/160000000)) (j:=-3) (v:=(128319753/160000000)) start19 end18 ?_ ?_ ?_
        · linear_combination p19
        · linear_combination p18
        · linear_combination (A-B)*l0 + B*hy
      · refine between (k:=-2) (b:=1) (j:=0) (v:=0) start18 e2 ?_ ?_ ?_
        · linear_combination p18
        · linear_combination p0
        · linear_combination (A-B)*hu + B*hy
    · have sub := sub_nonneg.mpr ab
      rcases le_total e (1/3) with end1|start1
      · refine between (k:=-3) (b:=1) (j:=1) (v:=0) start19 end1 ?_ ?_ ?_
        · linear_combination p19
        · linear_combination p1
        · linear_combination (B-A)*ye + A*hy
      · refine between (k:=0) (b:=0) (j:=-2) (v:=1) start1 e2 ?_ ?_ ?_
        · linear_combination p1
        · linear_combination p0
        · linear_combination (B-A)*yu + A*hy

/-- A qubit channel in its ordered Bell frame. Its largest two overlaps
are measured on one continuation with opposite transverse Bell signs. -/
structure Singleton extends Tree where
  y : ℝ
  hpos : 0 ≤ toTree.h
  ypos : 0 ≤ y
  yupper : y ≤ toTree.e
  order : toTree.h + y ≤ 1-2*toTree.e

theorem complementary (m : Singleton) (x : Shared) :
    score x m.toTree.e m.toTree.h m.y ≤ 10502/10000 := by
  let D := x.toTree.bell + (x.f.p.a+x.f.p.b)/2
  let C := (x.f.p.c+x.f.p.d-x.f.p.a-x.f.p.b)/2
  let A := (x.f.p.a-x.f.p.b)/2
  let B := (x.f.p.c-x.f.p.d)/2
  have expand (e h y : ℝ) : score x e h y = D+e*C+h*A+y*B := by
    unfold score linear D C A B
    ring
  rw [expand]
  apply cover D C A B _ _ _ (m.ypos.trans m.yupper) m.hpos m.ypos m.yupper m.order
  · exact support0 m.toTree
  · exact support1 m.toTree
  · exact support2 m.toTree
  · exact support3 m.toTree
  · exact support4 m.toTree
  · exact support5 m.toTree
  · exact support6 m.toTree
  · exact support7 m.toTree
  · exact support8 m.toTree
  · rw [← expand]; exact vertex0 x
  · rw [← expand]; exact vertex1 x
  · rw [← expand]; exact vertex2 x
  · rw [← expand]; exact vertex3 x
  · rw [← expand]; exact vertex4 x
  · rw [← expand]; exact vertex5 x
  · rw [← expand]; exact vertex6 x
  · rw [← expand]; exact vertex7 x
  · rw [← expand]; exact vertex8 x
  · rw [← expand]; exact vertex9 x
  · rw [← expand]; exact vertex10 x
  · rw [← expand]; exact vertex11 x
  · rw [← expand]; exact vertex12 x
  · rw [← expand]; exact vertex13 x
  · rw [← expand]; exact vertex14 x
  · rw [← expand]; exact vertex15 x
  · rw [← expand]; exact vertex16 x
  · rw [← expand]; exact vertex17 x
  · rw [← expand]; exact vertex18 x
  · rw [← expand]; exact vertex19 x
  · rw [← expand]; exact vertex20 x
  · rw [← expand]; exact vertex21 x

end ErasureStar


namespace ErasureStar
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
abbrev Q := Fin 4
abbrev Mat := Matrix Q Q ℝ
abbrev Basis4 := Matrix.unitaryGroup Q ℝ

/-- In the phased Bell basis (I, iZ, iX, iY), a real orthogonal basis
is an ordered maximally entangled basis. The permutation is kept explicit. -/
def diagAt (m : Mat) (u : Basis4) (p : Q ≃ Q) (i : Q) : ℝ :=
  (star (u:Mat) * m * (u:Mat)) (p i) (p i)

def Four.pack (v : Q → ℝ) : Four ℝ := ⟨v 0,v 1,v 2,v 3⟩

theorem ordered (m r : Mat) (pos : m.PosSemidef) (tr : m.trace = 1) :
    ∃ (u : Basis4) (p : Q ≃ Q),
      let d := diagAt m u p
      Antitone d ∧ 0 ≤ d 3 ∧ d 0 + d 1 + d 2 + d 3 = 1 ∧
      (m*r).trace = linear (Four.pack d) (Four.pack (diagAt r u p)) := by
  let h := pos.isHermitian
  let u := h.eigenvectorUnitary
  let t := (Fin.castOrderIso (Fintype.card_fin 4).symm)
  let p : Q ≃ Q := t.toEquiv.trans (Fintype.equivOfCardEq (Fintype.card_fin 4))
  have hu : star (u:Mat) * m * (u:Mat) = diagonal h.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply,u] using h.conjStarAlgAut_star_eigenvectorUnitary
  have hd : ∀ i, diagAt m u p i = h.eigenvalues (p i) := by
    intro i
    rw [diagAt,hu, Matrix.diagonal_apply_eq]
  have he : ∀ i, diagAt m u p i = h.eigenvalues₀ (t i) := by
    intro i
    rw [hd]
    unfold Matrix.IsHermitian.eigenvalues
    exact congrArg h.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin 4)).symm_apply_apply (t i))
  refine ⟨u,p,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    rw [he,he]
    exact h.eigenvalues₀_antitone (t.monotone hij)
  · rw [hd]
    exact pos.eigenvalues_nonneg _
  · have sum := h.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq,tr] at sum
    rw [← p.sum_comp h.eigenvalues, Fin.sum_univ_four] at sum
    simp only [hd]
    exact sum.symm
  · have spec : m = (u:Mat)*diagonal h.eigenvalues*star (u:Mat) := by
      simpa [Unitary.conjStarAlgAut_apply,u] using h.spectral_theorem
    have rewriteTrace : (m*r).trace =
        (diagonal h.eigenvalues * (star (u:Mat) * r * (u:Mat))).trace := by
      conv_lhs => rw [spec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [rewriteTrace]
    unfold Matrix.trace
    rw [← p.sum_comp, Fin.sum_univ_four]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Four.pack, linear, hd]
    rfl


/-- The four matrices are scaled by √2. The rows have unit squared norm
and are orthogonal. Dividing both by √2 gives the Bell normalization. -/
def magic (a b c d : ℝ) : Four ℂ :=
  ⟨⟨a,b⟩,⟨d,c⟩,⟨-d,c⟩,⟨a,-b⟩⟩

theorem magic_bell (a b c d : ℝ) (h : a^2 + b^2 + c^2 + d^2 = 1) :
    let z := magic a b c d
    Complex.normSq z.a + Complex.normSq z.b = 1 ∧
    Complex.normSq z.c + Complex.normSq z.d = 1 ∧
    z.a * star z.c + z.b * star z.d = 0 := by
  dsimp [magic]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · apply Complex.ext <;> simp <;> ring

/-- Traceless local terms in this basis. A reference bias and a spectator
bias occupy orthogonal imaginary subspaces. -/
structure Bias where
  x : ℝ
  y : ℝ
  z : ℝ

def rBias (b : Bias) : Mat :=
  Matrix.of (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (b.z) (Matrix.vecCons (b.x) (Matrix.vecCons (b.y) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (-b.z) (Matrix.vecCons (0) (Matrix.vecCons (-b.y) (Matrix.vecCons (b.x) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (-b.x) (Matrix.vecCons (b.y) (Matrix.vecCons (0) (Matrix.vecCons (-b.z) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (-b.y) (Matrix.vecCons (-b.x) (Matrix.vecCons (b.z) (Matrix.vecCons (0) Matrix.vecEmpty))))) Matrix.vecEmpty))))
def aBias (b : Bias) : Mat :=
  Matrix.of (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (b.z) (Matrix.vecCons (b.x) (Matrix.vecCons (-b.y) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (-b.z) (Matrix.vecCons (0) (Matrix.vecCons (-b.y) (Matrix.vecCons (-b.x) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (-b.x) (Matrix.vecCons (b.y) (Matrix.vecCons (0) (Matrix.vecCons (b.z) Matrix.vecEmpty))))) (Matrix.vecCons ((Matrix.vecCons (b.y) (Matrix.vecCons (b.x) (Matrix.vecCons (-b.z) (Matrix.vecCons (0) Matrix.vecEmpty))))) Matrix.vecEmpty))))

def complexPart (a b : Mat) : Matrix Q Q ℂ := fun i j => ⟨a i j,b i j⟩

theorem no_bias (m r : Mat) (a b : Bias) :
    ((complexPart m (rBias a) * complexPart r (aBias b)).trace).re = (m*r).trace := by
  simp [Matrix.trace, Matrix.mul_apply, complexPart, Fin.sum_univ_four, rBias, aBias]
  ring

/-- Each block consists of the outcomes conditional on a pair of padded
masks. Averaging is defined by incrementally mixing equiprobable entries. -/
def blend (t : ℝ) (x y : Point) : Point :=
  ⟨t*x.t+(1-t)*y.t,t*x.z+(1-t)*y.z,
    ⟨t*x.p.a+(1-t)*y.p.a,t*x.p.b+(1-t)*y.p.b,
     t*x.p.c+(1-t)*y.p.c,t*x.p.d+(1-t)*y.p.d⟩⟩

def mean : (m : ℕ) → (Fin (m+1) → Point) → Point
  | 0,x => x 0
  | m+1,x => blend (1/((m:ℝ)+2)) (x 0) (mean m (fun j => x j.succ))

theorem mean_valid {n m : ℕ} (x : Fin (m+1) → Point) (h : ∀ i, Ensemble n (x i)) :
    Ensemble n (mean m x) := by
  induction m with
  | zero => exact h 0
  | succ m ih =>
    rw [mean]
    exact Ensemble.mix (h 0) (ih _ (fun i => h i.succ)) _ (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg (α:=ℝ) m)])

theorem mean_p {m : ℕ} (x : Fin (m+1) → Point) (p : Four ℝ)
    (h : ∀ i, (x i).p = p) : (mean m x).p = p := by
  induction m with
  | zero => exact h 0
  | succ m ih =>
    have h' := ih (fun i => x i.succ) (fun i => h i.succ)
    simp only [mean,blend,h 0,h']
    cases p
    congr 1 <;> ring

theorem mean_sum {m : ℕ} (x : Fin (m+1) → Point) (q : Point → ℝ)
    (hq : ∀ t u v, q (blend t u v) = t*q u+(1-t)*q v) :
    ((m:ℝ)+1)*q (mean m x) = ∑ i, q (x i) := by
  induction m with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean,hq, Fin.sum_univ_succ, ← ih (fun i => x i.succ)]
    push_cast
    have hp : (m:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring

/-- A 3-bit split has six proper masks and two extreme masks. Each layer
uses one shared independent split. Their 8 × 8 ordered pairs can be listed
as 36 proper/proper, 24 mixed, 4 extreme/extreme positions. -/
structure Broadcast where
  live : Fin (6*6) → Point
  mixed : Fin (6*2+2*6) → Point
  lost : Fin (2*2) → Point
  live_ok : ∀ i, Ensemble 4 (live i)
  mixed_ok : ∀ i, Ensemble 2 (mixed i)
  lost_ok : ∀ i, Ensemble 1 (lost i)

def Broadcast.tree (w : Broadcast) : Tree :=
  ⟨mean 35 w.live,mean 23 w.mixed,mean 3 w.lost,mean_valid w.live w.live_ok,
    mean_valid w.mixed w.mixed_ok,mean_valid w.lost w.lost_ok⟩

def Broadcast.avg (w : Broadcast) (q : Point → ℝ) : ℝ :=
  ((∑ i, q (w.live i)) + (∑ i, q (w.mixed i)) + (∑ i, q (w.lost i)))/64

def plus (x : Point) : ℝ := 1/4 + (x.z+x.t)/16
def minus (x : Point) : ℝ := 1/4 + (x.z-x.t)/16

theorem avg_eq (w : Broadcast) (q : Point → ℝ)
    (hq : ∀ t u v, q (blend t u v) = t*q u+(1-t)*q v) :
    w.avg q = (9*q w.tree.f + 6*q w.tree.t + q w.tree.o)/16 := by
  unfold Broadcast.avg Broadcast.tree
  dsimp only
  have a := mean_sum (m:=35) w.live q hq
  have b := mean_sum (m:=23) w.mixed q hq
  have c := mean_sum (m:=3) w.lost q hq
  rw [← a, ← b, ← c]
  norm_num
  ring

theorem avg_plus (w : Broadcast) : w.avg plus = w.tree.bell := by
  rw [avg_eq w plus (by intros; unfold plus blend; dsimp; ring)]
  unfold plus Tree.bell Tree.h Tree.e
  ring
theorem avg_minus (w : Broadcast) :
    w.avg minus = (1-w.tree.e-w.tree.h)/2 := by
  rw [avg_eq w minus (by intros; unfold minus blend; dsimp; ring)]
  unfold minus Tree.h Tree.e
  ring


def Preserve (w : Broadcast) (p : Four ℝ) : Prop :=
  (∀ i, (w.live i).p = p) ∧ (∀ i, (w.mixed i).p = p) ∧ (∀ i, (w.lost i).p = p)

theorem share {w : Broadcast} {p : Four ℝ} (hp : Preserve w p) :
    ∃ x : Shared, x.toTree = w.tree ∧ x.f.p = p := by
  have a : w.tree.f.p = p := mean_p (m:=35) w.live p hp.1
  have b : w.tree.t.p = p := mean_p (m:=23) w.mixed p hp.2.1
  have c : w.tree.o.p = p := mean_p (m:=3) w.lost p hp.2.2
  exact ⟨⟨w.tree,b.trans a.symm,c.trans a.symm⟩,rfl,a⟩

/-- A pair of complementary receivers in phased Bell coordinates. The
singleton effect m and the spectator state r are not assumed diagonal.
A test realizes two Bell probabilities on the same 64 ordered mask pairs.
For the complementary test the spectator marginal is preserved per mask,
after averaging any instrument records. No score ceilings occur here. -/
structure Cut where
  m : Mat
  r : Mat
  bm : Bias
  br : Bias
  mpos : m.PosSemidef
  mtr : m.trace = 1
  other : ℝ
  test : ∀ (u : Basis4) (p : Q ≃ Q), ∃ w : Broadcast,
    w.avg plus = diagAt m u p 0 ∧ w.avg minus = diagAt m u p 1
  untouched : ∀ (u : Basis4) (p : Q ≃ Q), ∃ w : Broadcast,
    w.avg plus = other ∧ Preserve w (Four.pack (diagAt r u p))

def Cut.first (c : Cut) : ℝ :=
  ((complexPart c.m (rBias c.bm) * complexPart c.r (aBias c.br)).trace).re

theorem joint (c : Cut) : c.first + c.other ≤ 10502/10000 := by
  obtain ⟨u,p,ord,pos,tr,pay⟩ := ordered c.m c.r c.mpos c.mtr
  obtain ⟨w,h0,h1⟩ := c.test u p
  obtain ⟨v,hv,hp⟩ := c.untouched u p
  obtain ⟨x,hx,px⟩ := share hp
  rw [avg_plus,Tree.bell] at h0
  rw [avg_minus] at h1
  rw [avg_plus, ← hx] at hv
  let d := diagAt c.m u p
  have o01 : d 1 ≤ d 0 := ord (by decide : (0:Q) ≤ 1)
  have o12 : d 2 ≤ d 1 := ord (by decide : (1:Q) ≤ 2)
  have o23 : d 3 ≤ d 2 := ord (by decide : (2:Q) ≤ 3)
  change _ = d 0 at h0
  change _ = d 1 at h1
  change 0 ≤ d 3 at pos
  change d 0 + d 1 + d 2 + d 3 = 1 at tr
  have h2 : (w.tree.e + (d 2 - d 3))/2 = d 2 := by linarith only [h0,h1,tr]
  have h3 : (w.tree.e - (d 2 - d 3))/2 = d 3 := by linarith only [h0,h1,tr]
  let m : Singleton := ⟨w.tree, d 2 - d 3, by linarith only [h0,h1,o01],
    sub_nonneg.mpr o23, by linarith only [pos,h3], by linarith only [h1,h2,o12]⟩
  have cap := complementary m x
  change score x w.tree.e w.tree.h (d 2 - d 3) ≤ _ at cap
  rw [score, h0,h1,h2,h3,hv,px] at cap
  rw [Cut.first,no_bias,pay,add_comm]
  exact cap

theorem all_survive (w : Broadcast) : w.avg plus ≤ 191680247/320000000 := by
  rw [avg_plus,Tree.bell]
  linarith only [support0 w.tree]

/-- Empty first mask. The output is independent of a uniform reference.
The diagonal probabilities of the output can be arbitrary. -/
structure Replacement where
  p : ℝ
  q : ℝ
  total : p+q=1

def Replacement.bell (x : Replacement) : ℝ := (x.p/2+x.q/2)/2

/-- The eight equiprobable first masks grouped into four complementary pairs. -/
structure Memory where
  empty : Replacement
  full : Broadcast
  one : Cut
  two : Cut
  three : Cut

def Memory.fidelity (m : Memory) : ℝ :=
  (m.empty.bell + m.full.avg plus + (m.one.first+m.one.other) +
    (m.two.first+m.two.other) + (m.three.first+m.three.other))/8

theorem ceiling (m : Memory) : m.fidelity ≤ 1279872247/2560000000 := by
  unfold Memory.fidelity Replacement.bell
  linarith only [m.empty.total, all_survive m.full, joint m.one, joint m.two, joint m.three]

/-- The Bell measurement is a two-outcome statistical test. -/
def bellDistance (f : ℝ) := |1-f| + |0-(1-f)|

theorem exclusion (m : Memory) :
    1280127753/1280000000 ≤ bellDistance m.fidelity ∧ 1 < bellDistance m.fidelity := by
  have h := ceiling m
  have hp : 0 ≤ 1-m.fidelity := by linarith
  rw [bellDistance,zero_sub,abs_neg,abs_of_nonneg hp]
  constructor <;> linarith only [h]

end
end ErasureStar



namespace ErasureStar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Mask := Fin 8
abbrev History := Mask × Mask
abbrev Buckets := Fin 36 ⊕ Fin 24 ⊕ Fin 4

def extreme (i : ℕ) : Mask := if i=0 then 0 else 7
def route : Buckets → History
  | .inl i => (⟨i.val/6+1, by omega⟩,⟨i.val%6+1, by omega⟩)
  | .inr (.inl i) =>
    if i.val < 12 then (⟨i.val%6+1,by omega⟩,extreme (i.val/6))
    else (extreme ((i.val-12)/6),⟨i.val%6+1,by omega⟩)
  | .inr (.inr i) => (extreme (i.val/2),extreme (i.val%2))

def branchCount (i : Mask) : ℕ := if i=0 ∨ i=7 then 1 else 2
def paths (x : History) := branchCount x.1 * branchCount x.2
def opposite (m : Mask) : Mask := ⟨7-m.val,by omega⟩

theorem complementary_bits : ∀ m : Mask, m.val &&& (opposite m).val = 0 ∧
    m.val ||| (opposite m).val = 7 := by decide +kernel

theorem counts :
    (∀ i : Fin 36, paths (route (.inl i)) = 4) ∧
    (∀ i : Fin 24, paths (route (.inr (.inl i))) = 2) ∧
    (∀ i : Fin 4, paths (route (.inr (.inr i))) = 1) := by decide +kernel

def routing : Buckets ≃ History :=
  Equiv.ofBijective route (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · have h : ∀ i j : Buckets, route i = route j → i = j := by decide +kernel
      exact fun {i j} => h i j
    · simp [Buckets,History,Mask])

def swapL : History ≃ History := Equiv.mk
  (fun x => (opposite x.1,x.2)) (fun x => (opposite x.1,x.2))
  (by intro x; rcases x with ⟨i,j⟩; exact Prod.ext (Fin.ext (by simp [opposite]; omega)) rfl)
  (by intro x; rcases x with ⟨i,j⟩; exact Prod.ext (Fin.ext (by simp [opposite]; omega)) rfl)
def swapR : History ≃ History := Equiv.prodComm Mask Mask |>.trans
  (swapL.trans (Equiv.prodComm Mask Mask))

def prob (a : History → ℝ) := (∑ i, a i)/64
def simultaneous (a : History → ℝ) (i : History) :=
  (a i + a (swapL i) + a (swapR i) + a (swapR (swapL i)))/4

theorem balanced (a : History → ℝ) : prob (simultaneous a) = prob a := by
  unfold prob simultaneous
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, swapR.sum_comp a, swapL.sum_comp a,
    show (∑ i, a (swapR (swapL i))) = ∑ i, a i from (swapL.trans swapR).sum_comp a]
  ring

/-- The actual eight-by-eight array of simultaneous output statistics.
The live count depends on the masks, never on measurement results. -/
structure Run where
  out : History → Point
  localState : ∀ i, Ensemble (paths i) (out i)

def Run.broadcast (w : Run) : Broadcast where
  live i := w.out (route (.inl i))
  mixed i := w.out (route (.inr (.inl i)))
  lost i := w.out (route (.inr (.inr i)))
  live_ok i := by have h := w.localState (route (.inl i)); rw [counts.1 i] at h; exact h
  mixed_ok i := by have h := w.localState (route (.inr (.inl i))); rw [counts.2.1 i] at h; exact h
  lost_ok i := by have h := w.localState (route (.inr (.inr i))); rw [counts.2.2 i] at h; exact h

theorem marginal (w : Run) (q : Point → ℝ) (a : History → ℝ)
    (h : ∀ i, q (w.out i) = simultaneous a i) : w.broadcast.avg q = prob a := by
  rw [← balanced,prob,← routing.sum_comp, Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [← h]
  unfold Broadcast.avg
  rw [add_assoc]
  rfl

/-- The same physical score on one input, under all compatible mask splits. -/
structure PathTest where
  run : Run
  value : History → ℝ
  agree : ∀ i, plus (run.out i) = simultaneous value i

structure PairTest extends PathTest where
  second : History → ℝ
  agree2 : ∀ i, minus (run.out i) = simultaneous second i

/-- Locality at the individual-mask level. No aggregate inequality is assumed. -/
structure LocalCut where
  m : Mat
  r : Mat
  bm : Bias
  br : Bias
  mpos : m.PosSemidef
  mtr : m.trace = 1
  other : History → ℝ
  probe : ∀ (u : Basis4) (p : Q ≃ Q), ∃ test : PairTest,
    prob test.value = diagAt m u p 0 ∧ prob test.second = diagAt m u p 1
  remote : ∀ (u : Basis4) (p : Q ≃ Q), ∃ w : Run,
    (∀ i, plus (w.out i) = simultaneous other i) ∧
    ∀ i, (w.out i).p = Four.pack (diagAt r u p)

def LocalCut.reduce (c : LocalCut) : Cut where
  m := c.m
  r := c.r
  bm := c.bm
  br := c.br
  mpos := c.mpos
  mtr := c.mtr
  other := prob c.other
  test u p := by
    obtain ⟨w,h,k⟩ := c.probe u p
    exact ⟨w.run.broadcast,(marginal _ _ _ w.agree).trans h,(marginal _ _ _ w.agree2).trans k⟩
  untouched u p := by
    obtain ⟨w,h,k⟩ := c.remote u p
    exact ⟨w.broadcast,marginal _ _ _ h,fun _ => k _,fun _ => k _,fun _ => k _⟩

structure Trial where
  empty : Replacement
  full : PathTest
  a : LocalCut
  b : LocalCut
  c : LocalCut

def Trial.fidelity (x : Trial) : ℝ :=
  (x.empty.bell + prob x.full.value + (x.a.reduce.first + prob x.a.other) +
   (x.b.reduce.first + prob x.b.other) + (x.c.reduce.first + prob x.c.other))/8

theorem three_rounds (x : Trial) :
    x.fidelity ≤ 1279872247/2560000000 ∧
    1280127753/1280000000 ≤ bellDistance x.fidelity ∧ 1 < bellDistance x.fidelity := by
  let m : Memory := ⟨x.empty,x.full.run.broadcast,x.a.reduce,x.b.reduce,x.c.reduce⟩
  have eq : x.fidelity = m.fidelity := by
    unfold Trial.fidelity Memory.fidelity
    dsimp only [m]
    rw [marginal _ _ _ x.full.agree]
    rfl
  rw [eq]
  exact ⟨ceiling m,exclusion m⟩


/- Construct a concrete replacement experiment. This also rules out an
empty class of admissible histories or incompatible probe constraints. -/
namespace Example
open Matrix

def pole : Field := ⟨1,0,fun _ => 0,by norm_num,by norm_num,by norm_num,by simp⟩
def atBit (n : ℕ) (r : Bool) : Wire n := (r,false,fun _ => false)
def pulse (n : ℕ) (r : Bool) (i : Wire n) : ℂ := if i=atBit n r then 1 else 0

theorem off (n : ℕ) (r : Bool) (i j : Wire n) (h : j.1 = !i.1) :
    cross (pulse n r i) (pulse n r j) = 0 := by
  by_cases hi : i=atBit n r
  · have hj : j ≠ atBit n r := by
      intro hj
      rw [hi,hj] at h
      simp [atBit] at h
    simp [hj,cross,pulse]
  · simp [hi,cross,pulse]

def flat : Point := ⟨0,0,⟨1/4,1/4,1/4,1/4⟩⟩

theorem valid (n : ℕ) : Ensemble n flat := by
  have unit (r : Bool) : ∑ i, ‖pulse n r i‖^2 = 1 := by
    simp [pulse,apply_ite]
  have h (r : Bool) := Ensemble.pure (pulse n r) pole (unit r)
  have spin0 (r : Bool) (i : Wire n) : spin (pulse n r) pole i = 0 := by
    have e (j : Fin n) := off n r i (bf j i) rfl
    simp [spin,e,pole,lateral]
  have coords (r : Bool) (i : Wire n) : coord (pulse n r) i =
      if i = atBit n r then
        if r = false then (⟨1/2,1/2,0,0⟩ : Four ℝ) else ⟨0,0,1/2,1/2⟩
      else ⟨0,0,0,0⟩ := by
    simp only [coord,off n r i (af i) rfl]
    by_cases hi : i = atBit n r
    · subst i
      cases r <;> simp [pulse,atBit]
    · simp [hi,pulse]
  have diag (r : Bool) :
      ∑ i, zrow pole i * ‖pulse n r i‖^2 = if r = false then 4 else -4 := by
    simp [pulse,apply_ite]
    cases r <;> simp [zrow,pole,ones,count,sg,atBit] <;> ring
  have eq : blend (1/2) (purePoint (pulse n false) pole) (purePoint (pulse n true) pole)
      = flat := by
    have a := diag false
    have b := diag true
    simp [blend,purePoint,spin0,a,b,coords,apply_ite,flat]
    norm_num
  rw [← eq]
  exact Ensemble.mix (h false) (h true) _ (by norm_num) (by norm_num)

def run : Run := ⟨fun _ => flat,fun _ => valid _⟩
def quarter (_ : History) : ℝ := 1/4
theorem average : prob quarter = 1/4 := by
  norm_num [prob,quarter,History,Mask]
def test : PairTest :=
  ⟨⟨run,quarter,by intro i; norm_num [run,flat,plus,simultaneous,quarter]⟩,
    quarter,by intro i; norm_num [run,flat,minus,simultaneous,quarter]⟩

def mixed : Mat := (1/4:ℝ) • (1:Mat)
theorem is_mixed (u : Basis4) (p : Q ≃ Q) (i : Q) :
    diagAt mixed u p i = 1/4 := by
  simp [diagAt,mixed]
def cut : LocalCut where
  m := mixed
  r := mixed
  bm := ⟨0,0,0⟩
  br := ⟨0,0,0⟩
  mpos := by
    exact (Matrix.PosSemidef.one (n:=Q) (R:=ℝ)).smul (by norm_num : (0:ℝ) ≤ 1/4)
  mtr := by norm_num [mixed,Matrix.trace_smul,Q]
  other := quarter
  probe u p := ⟨test,average.trans (is_mixed _ _ _).symm,average.trans (is_mixed _ _ _).symm⟩
  remote u p := ⟨run,test.agree,by intro; simp [run,flat,Four.pack,is_mixed]⟩

def trial : Trial := ⟨⟨1,0,by norm_num⟩,test.toPathTest,cut,cut,cut⟩
theorem populated : ∃ x : Trial, x.fidelity = 1/4 := by
  refine ⟨trial,?_⟩
  simp only [Trial.fidelity,trial,test,cut,LocalCut.reduce,Cut.first,no_bias,average,
    Replacement.bell]
  norm_num [mixed,Matrix.smul_mul,Matrix.trace_smul,Q]
end Example
end
end ErasureStar


namespace ErasureStar
noncomputable section
set_option autoImplicit false

/-- Every Bloch ball direction, including either pole, admits the homogeneous
coordinates used by the certificate. The two spin-flip entries are conjugate. -/
theorem bloch (z : ℝ) (t : ℂ) (ball : z^2+‖t‖^2 ≤ 1) :
    ∃ f : Field, f.u^2-f.v^2=z ∧
      ((2*f.u*f.v:ℝ):ℂ)*f.phase false = t ∧
      ((2*f.u*f.v:ℝ):ℂ)*f.phase true = star t := by
  let u := Real.sqrt ((1+z)/2)
  let v := Real.sqrt ((1-z)/2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have a : u^2=(1+z)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖t‖])
  have b : v^2=(1-z)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖t‖])
  have unit : u^2+v^2=1 := by linarith
  have axis : u^2-v^2=z := by linarith
  let g := 2*u*v
  have ng : 0 ≤ g := by unfold g; positivity
  have gs : g^2 = 1-z^2 := by
    unfold g
    rw [mul_pow,mul_pow,a,b]
    ring
  have size : ‖t‖ ≤ g := by nlinarith
  by_cases h : g=0
  · have tz : t=0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    refine ⟨⟨u,v,fun _ => 0,hu,hv,unit,by simp⟩,axis,?_⟩
    simp [tz]
  have nz := Complex.ofReal_ne_zero.mpr h
  have hp : 0 < g := lt_of_le_of_ne ng (Ne.symm h)
  let phase (r : Bool) := (if r then star t else t)/(g:ℂ)
  have small (r : Bool) : ‖phase r‖ ≤ 1 := by
    unfold phase
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ng,div_le_iff₀ hp]
    cases r <;> simpa using size
  refine ⟨⟨u,v,phase,hu,hv,unit,small⟩,axis,?_⟩
  change (g:ℂ)*(t/(g:ℂ)) = t ∧ (g:ℂ)*(star t/(g:ℂ)) = star t
  constructor <;> field_simp

/-- The initial coin may select any trial independently of the input.
Allow countably supported coins by taking limits of finite mixtures. -/
inductive Randomized : ℝ → Prop
  | pure (x : Trial) : Randomized x.fidelity
  | mix {x y : ℝ} (a : Randomized x) (b : Randomized y) (p : ℝ)
      (hp : 0 ≤ p) (hq : p ≤ 1) : Randomized (p*x+(1-p)*y)
  | limit (x : ℕ → ℝ) (f : ℝ) (a : ∀ i, Randomized (x i))
      (h : Filter.Tendsto x Filter.atTop (nhds f)) : Randomized f

theorem randomized_ceiling {f : ℝ} (h : Randomized f) :
    f ≤ 1279872247/2560000000 := by
  induction h with
  | pure x => exact (three_rounds x).1
  | mix _ _ p hp hq a b =>
    have hc := sub_nonneg.mpr hq
    linear_combination p*a+(1-p)*b
  | limit x f _ h ih =>
    exact le_of_tendsto_of_tendsto h tendsto_const_nhds (Filter.Eventually.of_forall ih)

/-- Operational full distance via binary tests. A test reports the probability
of its positive outcome for the identity and for the stored channel. -/
def distinguish (tests : Set (ℝ × ℝ)) :=
  sSup ((fun t : ℝ × ℝ => |t.1-t.2| + |(1-t.1)-(1-t.2)|) '' tests)

theorem distinguish_bound {f : ℝ} (h : Randomized f) {tests : Set (ℝ × ℝ)}
    (probs : ∀ t ∈ tests, 0 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2 ∧ t.2 ≤ 1)
    (bell : ((1:ℝ),f) ∈ tests) :
    1280127753/1280000000 ≤ distinguish tests ∧ 1 < distinguish tests := by
  have x : |1-f| + |(1-1)-(1-f)| ≤ distinguish tests := by
    apply le_csSup
    · refine ⟨2,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨a,b,c,d⟩ := probs t ht
      simp only
      apply le_trans (add_le_add (abs_le.mpr ⟨?_,?_⟩ : |t.1-t.2| ≤ 1)
        (abs_le.mpr ⟨?_,?_⟩ : |(1-t.1)-(1-t.2)| ≤ 1)) <;> linarith
    · exact ⟨(1,f),bell,rfl⟩
  have hf := randomized_ceiling h
  have hp : 0 ≤ 1-f := by linarith
  rw [sub_self,zero_sub,abs_neg,abs_of_nonneg hp] at x
  constructor <;> linarith
end
end ErasureStar



namespace FourWitness
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

abbrev Rows := List (List ℤ)
def scale : ℤ := 10^8
def col0 : List (ℕ × ℤ) := [(0,9),(7,1),(11,1),(13,1)]
def col1 : List (ℕ × ℤ) := [(15,9),(8,-1),(4,1),(2,-1)]

def entry (a : List ℤ) (j : ℕ) := a[j]?.getD 0
def inner (k : Rows) (i j : ℕ) : ℤ :=
  (k.map (fun a => entry a i * entry a j)).sum

def size (m : ℕ) : ℕ :=
  ([0,1,2,3] : List ℕ).foldl (fun x i => if m.testBit i then 2*x else x) 1

def check (m : ℕ) (k : Rows) : Bool :=
  decide (k.length = 16) && k.all (fun a => decide (a.length = size m)) &&
  (List.range (size m)).all fun i =>
    decide ((((List.range (size m)).map fun j => |inner k i j|).sum) ≤ scale^2)

def index (w m : ℕ) : ℕ :=
  ([0,1,2,3] : List ℕ).foldl
    (fun x i => if m.testBit i then 2*x+(w.testBit i).toNat else x) 0

def amp (m l : ℕ) (r : List ℤ) (v : List (ℕ × ℤ)) : ℤ :=
  (v.map (fun p => if p.1 &&& (15-m) = l then p.2 * entry r (index p.1 m) else 0)).sum

structure Totals where
  base : ℤ
  coherence : ℤ
  deriving DecidableEq

def combine (x y : Totals) : Totals := ⟨x.base+y.base,x.coherence+y.coherence⟩
def collect (k : ℕ) (f : ℕ → Totals) : Totals :=
  ((List.range k).map f).foldl combine ⟨0,0⟩
def term (r s t u : ℤ) : Totals :=
  ⟨8*r*r+u*u+7*t*t-4*(r*r+s*s+t*t+u*u),2*r*u⟩

def one (m : ℕ) (k : Rows) : Totals :=
  collect 16 fun l => if l &&& m ≠ 0 then ⟨0,0⟩ else
    collect 8 fun j =>
    let x := k[2*j]?.getD []
    let y := k[2*j+1]?.getD []
    let r := amp m l x col0
    let s := amp m l x col1
    let t := amp m l y col0
    let u := amp m l y col1
    if j%2=0 then term r s t u else term s (-r) u (-t)

def totals (data : List Rows) : Totals :=
  collect 15 fun i => one (i+1) (data[i]?.getD [])

def valid (data : List Rows) : Bool :=
  decide (data.length=15) && (List.range 15).all fun i => check (i+1) (data[i]?.getD [])

def witness : List Rows :=

[
[[15168315, 0], [0, 0], [0, 30718438], [0, 0], [-33726339, 0], [0, 0], [0, 15575923], [0, 0], [-42990214, 0], [0, 0], [0, 91637408], [0, 0], [82366242, 0], [0, 0], [0, 20402293], [0, 0]],
[[-11320443, 0], [0, 0], [0, -1517350], [0, 0], [-68244466, 0], [0, 0], [0, -26973420], [0, 0], [70848632, 0], [0, 0], [0, 49490769], [0, 0], [13961080, 0], [0, 0], [0, -82587505], [0, 0]],
[[67392629, 0, 0, 0], [0, -67392629, 0, 0], [0, 0, 0, -52936030], [0, 0, 52936030, 0], [-9957549, 0, 0, 0], [0, 9957549, 0, 0], [0, 0, 0, 58186139], [0, 0, -58186139, 0], [25005868, 0, 0, 0], [0, -25005868, 0, 0], [0, 0, 0, 36122606], [0, 0, -36122606, 0], [-68801797, 0, 0, 0], [0, 68801797, 0, 0], [0, 0, 0, -50072021], [0, 0, 50072021, 0]],
[[-26838987, 0], [0, -2055876], [0, 72738830], [-5571820, 0], [78752024, 0], [0, 6032433], [0, 20839620], [-1596322, 0], [18403498, 0], [0, 1409715], [0, 64910597], [-4972175, 0], [-51775143, 0], [0, -3965994], [0, -1718684], [131652, 0]],
[[33023698, 0, 0, 0], [0, 33023698, 0, 0], [0, 0, 0, 8130134], [0, 0, -8130134, 0], [-59632330, 0, 0, 0], [0, -59632330, 0, 0], [0, 0, 0, 39713635], [0, 0, -39713635, 0], [72484113, 0, 0, 0], [0, 72484113, 0, 0], [0, 0, 0, 16759824], [0, 0, -16759824, 0], [-9968648, 0, 0, 0], [0, -9968648, 0, 0], [0, 0, 0, 89865101], [0, 0, -89865101, 0]],
[[-45673054, 0, 0, 0], [0, -32295726, 32295726, 0], [0, 0, 0, -85950867], [0, 60776441, 60776441, 0], [68973756, 0, 0, 0], [0, 48771810, -48771810, 0], [0, 0, 0, -15489158], [0, 10952489, 10952489, 0], [-49297147, 0, 0, 0], [0, -34858347, 34858347, 0], [0, 0, 0, -8804809], [0, 6225940, 6225940, 0], [-26949664, 0, 0, 0], [0, -19056290, 19056290, 0], [0, 0, 0, -47905216], [0, 33874103, 33874103, 0]],
[[-14705032, -2289069, -2289069, 867002, -29462036, 347369, -347369, -1633892], [0, -77715027, -56790994, -5442622, 10384826, 14101801, -14101801, 0], [4056227, 394969, 394969, 6498671, 67465, 9946888, -9946888, -36506047], [0, -8813342, -8813342, 83804328, 3198132, -1064596, 53009652, 0], [29591713, -7174811, -7174811, 1901947, -91729877, -138786, 138786, 3287968], [0, 28517605, -13588932, 40099527, -368067, 59691357, -59691357, 0], [-353204, 5364, 5364, 88254, 916, 135081, -135081, 3178835], [0, -74526, -74526, 1881149, 51145, -1491439, -3031777, 0], [-44867169, -912323, -912323, 222305, -11649291, -47058, 47058, -4985241], [0, -34711770, 29130466, 4101773, 516880, 7297176, -7297176, 0], [4340267, -65912, -65912, -1084484, -11258, -1659915, 1659915, -39062399], [0, 1470108, 1470108, -13995652, -533807, 32286979, 23295552, 0], [-82298115, -1673438, -1673438, 407766, -21367844, -86316, 86316, -9144235], [0, -42329565, 74773780, 13154769, -2269698, 14965087, -14965087, 0], [-9302384, 141266, 141266, 2324347, 24130, 3557653, -3557653, 83721458], [0, -3154238, -3154238, 29940724, 1143515, -69285288, -49843357, 0]],
[[-13651931, 0], [0, 0], [0, 51844288], [0, 0], [82781580, 0], [0, 0], [0, -34794084], [0, 0], [41146771, 0], [0, 0], [0, 50669104], [0, 0], [35604466, 0], [0, 0], [0, 59448157], [0, 0]],
[[54876396, 0, 0, 0], [0, -54876396, 0, 0], [0, 0, 0, 28896349], [0, 0, -28896349, 0], [77436954, 0, 0, 0], [0, -77436954, 0, 0], [0, 0, 0, 81637790], [0, 0, -81637790, 0], [20708784, 0, 0, 0], [0, -20708784, 0, 0], [0, 0, 0, 25668263], [0, 0, -25668263, 0], [-23730689, 0, 0, 0], [0, 23730689, 0, 0], [0, 0, 0, 42910518], [0, 0, -42910518, 0]],
[[-24341345, 0, 0, 0], [0, 68524060, -44182715, 0], [0, 0, 0, -21939333], [0, 19603887, 2335446, 0], [-15692365, 0, 0, 0], [0, 6259361, 9433004, 0], [0, 0, 0, -95721372], [0, 66627084, 29094288, 0], [51130977, 0, 0, 0], [0, 4502320, -55633297, 0], [0, 0, 0, 14736897], [0, -4748881, -9988016, 0], [-80912124, 0, 0, 0], [0, 19880950, 61031174, 0], [0, 0, 0, -11781703], [0, -1902078, 13683781, 0]],
[[9979190, 11197392, -11197392, -10949292, -72988803, -10810752, 10810752, 0], [0, -47625440, 33512734, 11446747, -29260271, 50958633, -50958633, 0], [0, -1461, 1461, 2063, 54662, -187082, 187082, 17818], [0, 15863284, -15863284, 96986883, -9397143, -974451, 949253, 0], [-77172644, 6681296, -6681296, -6533259, -43551195, -6450596, 6450596, 0], [0, 83385780, 25752820, -8731493, 511432, 32542309, -32542309, 0], [0, 0, 0, 0, 1, -2, 2, -7375840], [0, -87942, 87942, 125780, 3298163, -6073049, 16504062, 0], [-48717577, -4987880, 4987880, 4877364, 32512873, 4815653, -4815653, 0], [0, 13077547, 55819511, 6476580, -342206, -24259888, 24259888, 0], [0, 0, 0, 0, 10, -33, 33, -98069053], [0, 8111, -8111, 9407, -201398, 70028799, 68661786, 0], [39639582, 4058442, -4058442, -3968520, -26454450, -3918308, 3918308, 0], [0, 12020151, -68078986, -11920871, 7941328, 20710793, -20710793, 0], [0, 0, 0, 0, -2, 6, -6, 18109596], [0, -7504, 7504, 6746, 261919, -13700780, -11910057, 0]],
[[24790217, 0, 0, 0], [0, -17529330, 17529330, 0], [0, 0, 0, -81521509], [0, 57644412, 57644412, 0], [24727821, 0, 0, 0], [0, -17485210, 17485210, 0], [0, 0, 0, -32693936], [0, 23118104, 23118104, 0], [-87336264, 0, 0, 0], [0, 61756064, -61756064, 0], [0, 0, 0, -45267498], [0, 32008955, 32008955, 0], [33856417, 0, 0, 0], [0, -23940102, 23940102, 0], [0, 0, 0, -15365668], [0, 10865168, 10865168, 0]],
[[-49273843, 6125173, 6125173, 1254727, 42564633, -1670255, 1670255, -5474871], [0, 23995343, -46117222, -73745680, 7326359, 28044334, -28044334, 0], [-7670280, 927386, 927386, -838469, -71510, 2410669, -2410669, 69032519], [0, 40562806, 40562806, -29287245, -12449751, -69996243, -28231267, 0], [-43319716, -12409244, -12409244, -2409554, -85394291, 3040811, -3040811, -4813302], [0, 1619542, -60020796, -6858624, 4822556, -53348244, 53348244, 0], [5936544, 669053, 669053, -604905, -51590, 1739152, -1739152, -53428896], [0, 32873399, 32873399, -24392659, -9260090, 32330346, 43694512, 0], [-74366405, 3145666, 3145666, 567825, 21374594, -659507, 659507, -8262934], [0, 77229087, -28588097, 52960825, -7668828, 12388691, -12388691, 0], [-5165849, -582195, -582195, 526375, 44893, -1513371, 1513371, 46492641], [0, -20530431, -20530431, 13924934, 7435246, -7142111, -59013035, 0], [6563412, -277629, -277629, -50115, -1886474, 58207, -58207, 729268], [0, -4875296, 4463891, 1166988, -59969, -1200026, 1200026, 0], [1090071, 122852, 122852, -111073, -9473, 319344, -319344, -9810640], [0, 9097195, 9097195, -7246472, -1936371, 13893253, 66468, 0]],
[[36431272, -224802, -2723576, 100134, -2498774, 13767863, -13867997, 0], [0, -46612494, 28851419, -39385510, 12363100, 32020937, 7364574, 0], [0, 31902533, 75320568, -5364204, 43418035, 8056051, -2691847, 8076577], [0, -53363478, -1688894, 48862340, 51674583, -28692331, -34159050, 0], [-20736595, -1049909, -12720121, 467663, -11670212, 64301083, -64768745, 0], [0, -32767117, -35955595, -42573996, 32728358, 10125728, 32448268, 0], [0, 299971, 708220, -50438, 408249, 75749, -25311, -11565932], [0, -5091553, -2157134, 11692487, 2934419, 14575573, -6235280, 0], [-88436616, 145720, 1765466, -64908, 1619745, -8924550, 8989458, 0], [0, 53120361, -44492657, -1866268, 55563695, 6319517, -4453249, 0], [0, 748545, 1767284, -125863, 1018739, 189023, -63160, -28861495], [0, -4221078, -611605, 20875016, 3609472, 17202991, 11911568, 0], [-20533412, 33834, 409910, -15071, 376076, -2072122, 2087193, 0], [0, 2775281, -2044202, -18846264, 30745429, 19369094, -522830, 0], [0, 2456093, 5798734, -412976, 3342641, 620214, -207238, -94699062], [0, -2642888, 305817, 57343406, 2948706, 51496023, 55184157, 0]],
[[7677737, 2275015, -1648657, -8523878, -5980271, -37932155, 47452261, -16833410, -15697332, -175016, 19682527, 39763087, 5635523, 44532718, 40259075, -228511], [-979507, -33041968, 5662839, -19803366, 43164921, -34620681, 673417, 25283069, 10548456, 17452223, -55511880, 15277660, 21983847, 12504418, -18966517, 7157822], [-375012, -31180468, -71430014, 17535995, -13772670, 13482645, 11323110, 2340798, 6188799, 6980879, -460546, 349042, -502360, 5553672, -2527607, 54660472], [-9734423, 2694067, 4838820, -32313356, -5063239, 12684263, 50513825, -53767157, 27469331, 22699864, -17612119, -36323484, 345278, -3119084, -17067973, -800888], [-22001360, -3149852, 13512523, -13368078, -7324864, 70613586, -10564682, 3293367, 14662760, 2724615, -11012454, 35372125, 28004854, 38350475, 11190095, -2665249], [91440, 4192015, 7115787, -14528743, -1233359, 17059842, 38940232, 68272492, 9720707, 27955461, 12036996, -10696995, -45249891, 4972399, 4901639, -4352842], [-606338, -45904350, 44343266, 57096222, 32550003, 16010694, 18446929, -15864363, 941158, 421463, 9920463, -8631900, -13296565, 566330, 13522616, 14974569], [-8656047, 1544289, 149633, 7669206, -2190864, -25101763, -26400068, 10577213, 58210381, 4734510, 23851125, -44253464, 20604395, 38359716, 24205032, -88468], [-9382431, 269514, -611719, 586206, 551788, 1523060, -6754426, 2778312, -27055052, 68887842, 10117089, -7724011, 40178735, -34538458, 37527675, 159225], [-168283, 972068, 314239, 3527830, 8771688, -10212996, -12235882, -15952373, 43252209, 36718960, 40913148, 52671686, -14644391, -15413777, -35743363, -2020201], [144544, -47086083, -32130884, 13726168, -14436603, 2470250, 5273982, -1286662, 1605610, 3046188, -2080741, -1527753, -205813, 1596029, -1369172, -79341070], [26414339, -5922566, 1127359, -8957238, 5992379, 8006281, 33435263, 20967946, 33225627, -39317468, 16849039, 9569550, 47003482, -46550530, 11245319, -117505], [92164877, 768958, 2977006, -2653286, -1340264, 17038125, -13633102, -8156664, 390891, 21905668, -7042643, -6660979, -582359, 19231731, -471500, -394257], [1728209, -19066173, 37264439, 16002336, -79394490, -19350966, 4557370, 12308285, 4756592, 7932485, -16979243, 7085923, 12258182, -3722671, -18917137, 13872233], [13433, 56084138, -13928622, 62663373, 6860427, 1107197, 25795449, 8054907, 10961253, 11274298, -29476193, 5861676, 18345980, 7780787, -13763357, -14770808], [1606951, 4863134, -3773287, 1891800, -9602493, -3635810, -13767940, -12608222, 36032747, -946815, -44898498, 20262420, -39063791, -28430357, 58667947, -107341]]
]

theorem checked : valid witness = true := by decide +kernel
theorem summed : totals witness = ⟨94264946053860128499,5619493174661403130⟩ := by
  decide +kernel

noncomputable section

def fidelity (data : List Rows) : ℝ :=
  let q := totals data
  let w := ((3+3*Real.sqrt 2+2*Real.sqrt 3)/16)^3
  (16 + (q.base + 8*(q.coherence:ℝ)*w)/(8*84*10^16))/64

theorem crosses : 500502063/1000000000 < fidelity witness ∧
    fidelity witness < 500502064/1000000000 := by
  have a : 141421356/10^8 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have b : 173205080/10^8 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have c : Real.sqrt 2 ≤ 141421357/10^8 := by
    rw [Real.sqrt_le_iff]; norm_num
  have d : Real.sqrt 3 ≤ 173205081/10^8 := by
    rw [Real.sqrt_le_iff]; norm_num
  have lo := pow_le_pow_left₀ (by norm_num)
    (show ((3+3*(141421356/10^8)+2*(173205080/10^8))/16:ℝ)
      ≤ (3+3*Real.sqrt 2+2*Real.sqrt 3)/16 by linarith) 3
  have hi := pow_le_pow_left₀ (by positivity)
    (show (3+3*Real.sqrt 2+2*Real.sqrt 3)/16 ≤
      ((3+3*(141421357/10^8)+2*(173205081/10^8))/16:ℝ) by linarith) 3
  unfold fidelity
  rw [summed]
  norm_num
  constructor <;> linarith only [lo,hi]


theorem symm (k : Rows) (i j : ℕ) : inner k i j = inner k j i := by
  unfold inner
  simp_rw [mul_comm (entry _ i)]

theorem cap {m : ℕ} {k : Rows} (h : check m k = true) (i : Fin (size m)) :
    ∑ j : Fin (size m), |(inner k i j : ℝ)| ≤ (scale:ℝ)^2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  have z := h.2 i i.isLt
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at z
  rw [Fin.sum_univ_eq_sum_range (fun j => |(inner k i j : ℝ)|)]
  exact_mod_cast z

def quad {d : ℕ} (k : Rows) (x : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (inner k i j:ℝ) * (star (x i) * x j).re

theorem contraction {m : ℕ} {k : Rows} (h : check m k = true)
    (x : Fin (size m) → ℂ) : quad k x ≤ (scale:ℝ)^2 * ∑ i, ‖x i‖^2 := by
  let D (i j : Fin (size m)) := |(inner k i j : ℝ)| * ‖x i‖^2
  have pair (i j : Fin (size m)) :
      2*((inner k i j:ℝ) * (star (x i) * x j).re) ≤ D i j + D j i := by
    have a : |(star (x i) * x j).re| ≤ ‖x i‖*‖x j‖ := by
      simpa [norm_mul] using Complex.abs_re_le_norm (star (x i)*x j)
    have b := (le_abs_self ((inner k i j:ℝ)*(star (x i)*x j).re))
    rw [abs_mul] at b
    have c := b.trans (mul_le_mul_of_nonneg_left a (abs_nonneg _))
    unfold D
    rw [symm k j i]
    nlinarith only [c,mul_nonneg (abs_nonneg (inner k i j:ℝ))
      (sq_nonneg (‖x i‖ - ‖x j‖))]
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => pair i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at a
  rw [Finset.sum_comm (f:=fun i j => D j i)] at a
  have b : ∑ i, ∑ j, D i j ≤ (scale:ℝ)^2 * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold D
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (cap h i) (sq_nonneg _)
  unfold quad
  linarith

theorem every_mask (i : Fin 15) (x : Fin (size (i.val+1)) → ℂ) :
    quad (witness[i.val]?.getD []) x ≤ (scale:ℝ)^2 * ∑ j, ‖x j‖^2 := by
  have h := checked
  unfold valid at h
  rw [Bool.and_eq_true,List.all_eq_true] at h
  exact contraction (h.2 i.val (List.mem_range.mpr i.isLt)) x

end
end FourWitness



/- Explicit measurement identities for the storage theorem. -/
namespace ErasureStar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ}

/-- A one-qubit replacement state in Bloch coordinates. The parameter t is
the transverse entry of its transpose, doubled. -/
structure Bloch where
  z : ℝ
  t : ℂ
  inside : z^2 + ‖t‖^2 ≤ 1

/-- Conditional on cut records, only the average one-qubit marginal
of a regenerated subtree enters. No independence between its leaves
is assumed. -/
theorem bloch_avg (a b : Bloch) (p : ℝ) (h : 0 ≤ p) (l : p ≤ 1) :
    (p*a.z+(1-p)*b.z)^2 + ‖(p:ℂ)*a.t+((1-p:ℝ):ℂ)*b.t‖^2 ≤ 1 := by
  have k := sub_nonneg.mpr l
  have e := norm_add_le ((p:ℂ)*a.t) (((1-p:ℝ):ℂ)*b.t)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg h,
      Real.norm_of_nonneg k] at e
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  have pos := mul_nonneg h k
  linear_combination f + p*a.inside + (1-p)*b.inside +
    p*(1-p)*sq_nonneg (a.z-b.z) + p*(1-p)*sq_nonneg (‖a.t‖-‖b.t‖)

def Bloch.entry (b : Bloch) (r : Bool) : ℂ := if r then star b.t else b.t

/-- Unscaled Born probability for the Bell sign s=±1 on a live receiver,
written in the original computational basis. -/
def liveBell (s : ℝ) (ψ : Wire n → ℂ) (j : Fin n) : ℝ :=
  ∑ i : Wire n, if i.1 = i.2.2 j then
    (‖ψ i‖^2 + s*cross (ψ i) (ψ (bf j i)))/2 else 0

/-- Product test against the regenerated output. -/
def lostBell (s : ℝ) (ψ : Wire n → ℂ) (b : Bloch) : ℝ :=
  ∑ i : Wire n, ((1+(sg i.1:ℝ)*b.z)*‖ψ i‖^2 +
    s*cross (ψ i) (b.entry i.1 * ψ (rf i)))/4

def averageBell (s : ℝ) (ψ : Wire n → ℂ) (b : Bloch) : ℝ :=
  ((∑ j, liveBell s ψ j)+(4-(n:ℝ))*lostBell s ψ b)/4

theorem live_row (s : ℝ) (ψ : Wire n → ℂ) (i : Wire n) :
    (∑ j : Fin n, if i.1 = i.2.2 j then (‖ψ i‖^2 + s*cross (ψ i) (ψ (bf j i)))/2 else 0) =
    (count n i.1 (ones i):ℝ)*‖ψ i‖^2/2 +
    s*(∑ j : Fin n, if i.1 = i.2.2 j then 2*cross (ψ i) (ψ (bf j i)) else 0)/4 := by
  rw [← match_count, Finset.sum_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem project (s : ℝ) (ψ : Wire n → ℂ) (unit : ∑ i, ‖ψ i‖^2=1)
    (b : Bloch) (f : Field) (hz : f.u^2-f.v^2=b.z)
    (ht : ∀ r, ((2*f.u*f.v:ℝ):ℂ)*f.phase r = b.entry r) :
    averageBell s ψ b = 1/4 + ((purePoint ψ f).z+s*(purePoint ψ f).t)/16 := by
  have cross_eq (i : Wire n) :
      cross (ψ i) (b.entry i.1 * ψ (rf i)) =
       2*f.u*f.v*cross (ψ i) (f.phase i.1 * ψ (rf i)) := by
    rw [← ht]
    unfold cross
    rw [mul_assoc _ (f.phase i.1) _,mul_left_comm,Complex.re_ofReal_mul]
  simp only [averageBell, liveBell, lostBell, purePoint]
  rw [Finset.sum_comm]
  conv_rhs => lhs; lhs; rw [← unit]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [live_row,cross_eq,zrow,hz,spin,lateral]
  ring

theorem born (ψ : Wire n → ℂ) (unit : ∑ i, ‖ψ i‖^2=1) (b : Bloch) :
    ∃ q : Point, Ensemble n q ∧ plus q = averageBell 1 ψ b ∧
      minus q = averageBell (-1) ψ b ∧
      q.p = ⟨∑ i, (coord ψ i).a, ∑ i, (coord ψ i).b, ∑ i, (coord ψ i).c,
        ∑ i, (coord ψ i).d⟩ := by
  obtain ⟨f,hz,ht,hs⟩ := bloch b.z b.t b.inside
  have e (r : Bool) : ((2*f.u*f.v:ℝ):ℂ)*f.phase r = b.entry r := by
    cases r
    · exact ht
    · exact hs
  refine ⟨purePoint ψ f,Ensemble.pure ψ f unit,?_,?_,rfl⟩
  · rw [project _ _ unit b f hz e,plus,one_mul]
  · rw [project _ _ unit b f hz e,minus]; ring


/-- Conditional live wavefunctions and one-qubit lost marginals may be
mixed in arbitrary proportions or approached by limits. -/
structure Reading where
  a : ℝ
  b : ℝ
  p : Four ℝ

def Reading.point (x : Reading) : Point := ⟨8*(x.a-x.b),8*(x.a+x.b)-4,x.p⟩
def Reading.ofPoint (x : Point) : Reading := ⟨plus x,minus x,x.p⟩

theorem Reading.recover (x : Point) : (Reading.ofPoint x).point = x := by
  cases x
  unfold Reading.ofPoint Reading.point plus minus
  dsimp
  congr 1 <;> ring

def read (ψ : Wire n → ℂ) (b : Bloch) : Reading :=
  ⟨averageBell 1 ψ b,averageBell (-1) ψ b,⟨∑ i, (coord ψ i).a,
   ∑ i, (coord ψ i).b, ∑ i, (coord ψ i).c, ∑ i, (coord ψ i).d⟩⟩

inductive Physical (n : ℕ) : Reading → Prop
  | state (ψ : Wire n → ℂ) (unit : ∑ i, ‖ψ i‖^2=1) (b : Bloch) :
      Physical n (read ψ b)
  | mixture {x y} (hx : Physical n x) (hy : Physical n y)
      (p : ℝ) (pp : 0 ≤ p) (pq : p ≤ 1) :
      Physical n (Reading.ofPoint (blend p x.point y.point))
  | limit (x : ℕ → Reading) (y : Reading) (hx : ∀ i, Physical n (x i))
      (ha : Filter.Tendsto (fun i => (x i).a) Filter.atTop (nhds y.a))
      (hb : Filter.Tendsto (fun i => (x i).b) Filter.atTop (nhds y.b))
      (hp : ∀ k : Four ℝ → ℝ, (k = Four.a ∨ k = Four.b ∨ k = Four.c ∨ k = Four.d) →
        Filter.Tendsto (fun i => k (x i).p) Filter.atTop (nhds (k y.p))) : Physical n y

theorem Physical.sound {x : Reading} (a : Physical n x) : Ensemble n x.point := by
  induction a with
  | state ψ unit b =>
    obtain ⟨q,hq,h1,h2,h3⟩ := born ψ unit b
    have he : read ψ b = Reading.ofPoint q := by rw [read,Reading.ofPoint,h1,h2,h3]
    rw [he,Reading.recover]
    exact hq
  | mixture _ _ p pp pq x y =>
    rw [Reading.recover]; exact Ensemble.mix x y p pp pq
  | limit x y _ ha hb hp ih =>
    exact Ensemble.lim (fun i => (x i).point) y.point ih
      ((ha.sub hb).const_mul 8) (((ha.add hb).const_mul 8).sub_const 4)
      (hp _ (Or.inl rfl)) (hp _ (by right; left; rfl))
      (hp _ (by right; right; left; rfl)) (hp _ (by right; right; right; rfl))

theorem plus_read (x : Reading) : plus x.point = x.a := by
  unfold plus Reading.point; dsimp; ring
theorem minus_read (x : Reading) : minus x.point = x.b := by
  unfold minus Reading.point; dsimp; ring

/-- Compatibility of four disjoint paths is imposed before taking any
mask average. Inputs to this predicate are single-path probabilities. -/
def CanRun (a : History → ℝ) (b : Option (History → ℝ)) (p : Option (Four ℝ)) :=
  ∀ i, ∃ x : Reading, Physical (paths i) x ∧ x.a = simultaneous a i ∧
    (∀ v, b = some v → x.b = simultaneous v i) ∧
    (∀ r, p = some r → x.p = r)

theorem realize {a b p} (h : CanRun a b p) :
    ∃ w : Run, (∀ i, plus (w.out i) = simultaneous a i) ∧
      (∀ v, b = some v → ∀ i, minus (w.out i) = simultaneous v i) ∧
      (∀ r, p = some r → ∀ i, (w.out i).p = r) := by
  let q i := Classical.choose (h i)
  have r i := Classical.choose_spec (h i)
  refine ⟨⟨fun i => (q i).point,fun i => (r i).1.sound⟩,
    fun i => (plus_read _).trans (r i).2.1,fun v hv i =>
    (minus_read _).trans ((r i).2.2.1 v hv),fun t ht i => (r i).2.2.2 t ht⟩

/-- Bell coordinates of a complementary first cut. The singleton probe
provides the actual response on each subsequent mask pair in any Bell frame.
The remote probabilities apply with a spectator left untouched. -/
structure Device where
  effect : Mat
  state : Mat
  biasR : Bias
  biasA : Bias
  pos : effect.PosSemidef
  tr : effect.trace = 1
  response : Basis4 → (Q ≃ Q) → Q → History → ℝ
  remote : History → ℝ
  tomography : ∀ u p i, prob (response u p i) = diagAt effect u p i
  locality : ∀ u p, CanRun (response u p 0) (some (response u p 1)) none
  spectator : ∀ u p, CanRun remote none (some (Four.pack (diagAt state u p)))

def Device.cut (d : Device) : LocalCut where
  m := d.effect
  r := d.state
  bm := d.biasR
  br := d.biasA
  mpos := d.pos
  mtr := d.tr
  other := d.remote
  probe u p := by
    obtain ⟨w,a,b,_⟩ := realize (d.locality u p)
    exact ⟨⟨⟨w,d.response u p 0,a⟩,d.response u p 1,b _ rfl⟩,
      d.tomography u p 0,d.tomography u p 1⟩
  remote u p := by
    obtain ⟨w,a,_,b⟩ := realize (d.spectator u p)
    exact ⟨w,a,b _ rfl⟩

def Device.pay (d : Device) :=
  ((complexPart d.effect (rBias d.biasR)*complexPart d.state (aBias d.biasA)).trace).re +
    prob d.remote

def actual (x : Replacement) (full : History → ℝ) (a b c : Device) :=
  (x.bell+prob full+a.pay+b.pay+c.pay)/8

theorem converse (x : Replacement) (full : History → ℝ) (a b c : Device)
    (locality : CanRun full none none) :
    actual x full a b c ≤ 1279872247/2560000000 ∧ 1 < bellDistance (actual x full a b c) := by
  obtain ⟨w,h,_⟩ := realize locality
  let t : Trial := ⟨x,⟨w,full,h⟩,a.cut,b.cut,c.cut⟩
  exact ⟨(three_rounds t).1,(three_rounds t).2.2⟩

end
end ErasureStar


namespace ErasureStar.Example
open Matrix
noncomputable section
def bg : Bloch := ⟨1,0,by norm_num⟩

theorem populated_reading (n : ℕ) : Physical n (Reading.ofPoint flat) := by
  have unit (r : Bool) : ∑ i, ‖pulse n r i‖^2 = 1 := by
    simp [pulse,apply_ite]
  have obs (r : Bool) : Physical n (Reading.ofPoint (purePoint (pulse n r) pole)) := by
    have z : pole.u^2 - pole.v^2 = bg.z := by norm_num [bg,pole]
    have t (j) : ((2*pole.u*pole.v:ℝ):ℂ)*pole.phase j = bg.entry j := by
      cases j <;> norm_num [bg,pole,Bloch.entry]
    have eq : read (pulse n r) bg = Reading.ofPoint (purePoint (pulse n r) pole) := by
      rw [read,project _ _ (unit r) bg pole z t,project _ _ (unit r) bg pole z t]
      simp only [Reading.ofPoint,plus,minus,one_mul,neg_one_mul,sub_eq_add_neg]
      rfl
    rw [← eq]
    exact Physical.state _ (unit r) _
  have spin0 (r : Bool) (i : Wire n) : spin (pulse n r) pole i = 0 := by
    have e (j : Fin n) := off n r i (bf j i) rfl
    simp [spin,e,pole,lateral]
  have coords (r : Bool) (i : Wire n) : coord (pulse n r) i =
      if i = atBit n r then
        if r = false then (⟨1/2,1/2,0,0⟩ : Four ℝ) else ⟨0,0,1/2,1/2⟩
      else ⟨0,0,0,0⟩ := by
    simp only [coord,off n r i (af i) rfl]
    by_cases hi : i = atBit n r
    · subst i
      cases r <;> simp [pulse,atBit]
    · simp [hi,pulse]
  have diag (r : Bool) :
      ∑ i, zrow pole i * ‖pulse n r i‖^2 = if r = false then 4 else -4 := by
    simp [pulse,apply_ite]
    cases r <;> simp [zrow,pole,ones,count,sg,atBit] <;> ring
  have eq : blend (1/2) (purePoint (pulse n false) pole) (purePoint (pulse n true) pole)
      = flat := by
    have a := diag false
    have b := diag true
    simp [blend,purePoint,spin0,a,b,coords,apply_ite,flat]
    norm_num
  have hh := Physical.mixture (obs false) (obs true) (1/2) (by norm_num) (by norm_num)
  rw [Reading.recover,Reading.recover,eq] at hh
  exact hh

theorem can : CanRun quarter (some quarter) (some flat.p) := by
  intro i
  refine ⟨Reading.ofPoint flat,populated_reading _,test.agree i,?_,?_⟩
  · intro v h; cases h; exact test.agree2 i
  · intro r h; cases h; rfl

def device : Device where
  effect := mixed
  state := mixed
  biasR := ⟨0,0,0⟩
  biasA := ⟨0,0,0⟩
  pos := cut.mpos
  tr := cut.mtr
  response _ _ _ := quarter
  remote := quarter
  tomography u p i := average.trans (is_mixed u p i).symm
  locality _ _ i := by
    obtain ⟨q,h,a,b,_⟩ := can i
    exact ⟨q,h,a,b,by simp⟩
  spectator u p i := by
    obtain ⟨q,h,a,_,b⟩ := can i
    refine ⟨q,h,a,by simp,?_⟩
    simp only [Four.pack,is_mixed]
    exact b

theorem feasible :
    ∃ d : Device, ∃ f, CanRun f none none ∧ actual ⟨1,0,by norm_num⟩ f d d d = 1/4 := by
  refine ⟨device,quarter,?_,?_⟩
  · intro i
    obtain ⟨q,h,a,_⟩ := can i
    exact ⟨q,h,a,by simp,by simp⟩
  · simp only [actual,device,Device.pay,no_bias,average,Replacement.bell]
    norm_num [mixed,Matrix.smul_mul,Matrix.trace_smul,Q]
end
end ErasureStar.Example

namespace FourWitness
noncomputable section
set_option autoImplicit false

/-- Squared norm in each computational output row summed over all
regular outcomes. The witness entries have common denominator 10^8. -/
def output {d : ℕ} (k : Rows) (x : Fin d → ℂ) : ℝ :=
  (k.map fun a => ‖∑ i : Fin d, (entry a i:ℂ)*x i‖^2).sum

theorem output_quad {d : ℕ} (k : Rows) (x : Fin d → ℂ) : output k x = quad k x := by
  induction k with
  | nil => simp [output,quad,inner]
  | cons a k ih =>
    have term : ‖∑ i : Fin d, (entry a i:ℂ)*x i‖^2 =
        ∑ i : Fin d, ∑ j : Fin d, (entry a i : ℝ)*entry a j*(star (x i)*x j).re := by
      have aux (z : ℂ) : ‖z‖^2 = (star z*z).re := by
        rw [← Complex.normSq_eq_norm_sq,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
        rfl
      rw [aux]
      rw [star_sum, Finset.sum_mul,Complex.re_sum]
      simp only [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp
      ring
    rw [output,List.map_cons,List.sum_cons,term]
    change _ + output k x = _
    rw [ih]
    simp only [quad,inner,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      add_mul,Finset.sum_add_distrib]

theorem fallback (i : Fin 15) (x : Fin (size (i.val+1)) → ℂ) :
    0 ≤ (scale:ℝ)^2 * (∑ j, ‖x j‖^2) - output (witness[i.val]?.getD []) x := by
  rw [output_quad]
  exact sub_nonneg.mpr (every_mask i x)

/-- One three-step refreshed-mode Kraus trace after separating a
decay to the vacuum. The subtracted term is the replacement score
on the consumed mass. -/
theorem score_term (r s t u : ℤ) (w : ℝ) :
    ((term r s t u).base:ℝ)/8+(term r s t u).coherence*w =
    (r:ℝ)^2+(u:ℝ)^2/8+7*(t:ℝ)^2/8+2*w*r*u-
      ((r:ℝ)^2+(s:ℝ)^2+(t:ℝ)^2+(u:ℝ)^2)/2 := by
  unfold term
  push_cast
  ring

/-- For a Pauli channel with identity mass p, group the other three
outcomes into a single probability y. This covers every binary test. -/
def tests (p : ℝ) : Set (ℝ × ℝ) :=
  {t | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ t = (x,p*x+(1-p)*y)}

theorem pauli (p : ℝ) (hp : p ≤ 1) : ErasureStar.distinguish (tests p) = 2*(1-p) := by
  have h : ((1:ℝ),p) ∈ tests p :=
    ⟨1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  let dist (t : ℝ × ℝ) := |t.1-t.2| + |(1-t.1)-(1-t.2)|
  have le : ∀ a ∈ dist '' tests p, a ≤ 2*(1-p) := by
    rintro _ ⟨_,⟨x,y,hx,kx,hy,ky,rfl⟩,rfl⟩
    have hab : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hpos := sub_nonneg.mpr hp
    change |x- _| + |(1-x)-(1-_)| ≤ _
    rw [show x-(p*x+(1-p)*y)=(1-p)*(x-y) by ring,
        show (1-x)-(1-(p*x+(1-p)*y))= -((1-p)*(x-y)) by ring,abs_neg,
        abs_mul,abs_of_nonneg hpos]
    nlinarith
  apply le_antisymm
  · exact csSup_le ⟨_,(1,p),h,rfl⟩ le
  · have hit : dist (1,p) = 2*(1-p) := by
      change |1-p| + |(1-1)-(1-p)| = 2*(1-p)
      rw [sub_self,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hp)]
      ring
    rw [← hit]
    exact le_csSup ⟨_,le⟩ ⟨(1,p),h,rfl⟩

theorem strict_advantage : ErasureStar.distinguish (tests (fidelity witness)) < 1 := by
  have a := crosses
  rw [pauli _ (by linarith)]
  linarith
end
end FourWitness


namespace ErasureStar
/-- The finite separation in the specified operational model. The
upper witness uses the explicit Pauli score expression. -/
theorem separation :
    (∀ (x : Replacement) (f : History → ℝ) (a b c : Device),
      CanRun f none none →
      actual x f a b c ≤ 1279872247/2560000000 ∧ 1 < bellDistance (actual x f a b c)) ∧
    (∀ (i : Fin 15) (x : Fin (FourWitness.size (i.val+1)) → ℂ),
      FourWitness.output (FourWitness.witness[i.val]?.getD []) x ≤
      (FourWitness.scale:ℝ)^2 * ∑ j, ‖x j‖^2) ∧
    (500502063/1000000000 < FourWitness.fidelity FourWitness.witness) ∧
    distinguish (FourWitness.tests (FourWitness.fidelity FourWitness.witness)) < 1 := by
  exact ⟨converse,fun i x => sub_nonneg.mp (FourWitness.fallback i x),
    FourWitness.crosses.1,FourWitness.strict_advantage⟩
end ErasureStar



namespace FourWitness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

def component (col : List (ℕ × ℤ)) (w : ℕ) := (col.map (fun p => if p.1=w then p.2 else 0)).sum
def scaled (a b : ℂ) (i : Fin 16) :=
  (component col0 i:ℂ)*a + (component col1 i:ℂ)*b

theorem encoder (a b : ℂ) :
    ∑ i : Fin 16, ‖scaled a b i‖^2 = 84*(‖a‖^2+‖b‖^2) := by
  unfold scaled
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ‖(component col0 i:ℂ)*a+(component col1 i:ℂ)*b‖^2)]
  norm_num [component,col0,col1,Finset.sum_range_succ,norm_mul]
  ring

/-- Entries needed for the unnormalized Bell test. The output bit precedes
the reference bit. Only the 10 population can decay into 00. -/
structure Block where
  p00 : ℝ
  p10 : ℝ
  p11 : ℝ
  q : ℝ

def damp (z : ℝ) (x : Block) : Block :=
  ⟨x.p00 + (1-z)*x.p10,z*x.p10,z*x.p11,Real.sqrt z * x.q⟩

def bin (f : ℝ → ℝ) := (f 0+4*f (1/4)+6*f (1/2)+4*f (3/4)+f 1)/16
def refresh (x : Block) : Block :=
  ⟨bin fun z => (damp z x).p00,bin fun z => (damp z x).p10,
    bin fun z => (damp z x).p11,bin fun z => (damp z x).q⟩

def factor := (3+3*Real.sqrt 2+2*Real.sqrt 3)/16

theorem step (x : Block) :
    refresh x = ⟨x.p00+x.p10/2,x.p10/2,x.p11/2,factor*x.q⟩ := by
  have r1 : Real.sqrt (1/4)=1/2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have r2 : Real.sqrt (1/2)=Real.sqrt 2/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
      Real.sqrt_nonneg 2,Real.sqrt_nonneg (1/2)]
  have r3 : Real.sqrt (3/4)=Real.sqrt 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4),
      Real.sqrt_nonneg 3,Real.sqrt_nonneg (3/4)]
  simp only [refresh,bin,damp,factor,r1,r2,r3,Real.sqrt_zero,Real.sqrt_one]
  congr 1 <;> ring

def initial (r t u : ℤ) : Block :=
  ⟨(r:ℝ)^2,(t:ℝ)^2,(u:ℝ)^2,(r:ℝ)*u⟩

def traceScore (r s t u : ℤ) : ℝ :=
  let z := refresh (refresh (refresh (initial r t u)))
  z.p00 + z.p11 + 2*z.q - ((r:ℝ)^2+(s:ℝ)^2+(t:ℝ)^2+(u:ℝ)^2)/2

def lin (x : Totals) := (x.base:ℝ)/8+x.coherence*factor^3

theorem branch (r s t u : ℤ) : lin (term r s t u) = traceScore r s t u := by
  rw [lin,score_term,traceScore]
  simp only [step,initial]
  ring

theorem lin_add (x y : Totals) : lin (combine x y) = lin x + lin y := by
  unfold lin combine
  push_cast
  ring

theorem accumulate (l : List Totals) (c : Totals) :
    lin (l.foldl combine c) = lin c + (l.map lin).sum := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,lin_add,List.map_cons,List.sum_cons,add_assoc]

theorem lin_collect (k : ℕ) (f : ℕ → Totals) :
    lin (collect k f) = ((List.range k).map fun i => lin (f i)).sum := by
  rw [collect,accumulate,List.map_map]
  have z : lin ⟨0,0⟩ = 0 := by simp [lin]
  rw [z,zero_add]
  rfl

def branchSum (m : ℕ) (k : Rows) : ℝ :=
  ((List.range 16).map fun l => if l &&& m ≠ 0 then (0:ℝ) else
    ((List.range 8).map fun j =>
      let x := k[2*j]?.getD []
      let y := k[2*j+1]?.getD []
      let r := amp m l x col0
      let s := amp m l x col1
      let t := amp m l y col0
      let u := amp m l y col1
      if j%2=0 then traceScore r s t u else traceScore s (-r) u (-t)).sum).sum

theorem mask_sum (m : ℕ) (k : Rows) : lin (one m k) = branchSum m k := by
  have z : lin ⟨0,0⟩ = 0 := by simp [lin]
  simp only [one,lin_collect,apply_ite lin,z,branch,branchSum]

def channelScore (data : List Rows) : ℝ :=
  (16+((List.range 15).map fun i =>
    branchSum (i+1) (data[i]?.getD [])).sum/(84*10^16))/64

theorem agrees (data : List Rows) : channelScore data = fidelity data := by
  have h : lin (totals data) =
      ((List.range 15).map fun i => branchSum (i+1) (data[i]?.getD [])).sum := by
    simp only [totals,lin_collect,mask_sum]
  rw [channelScore,← h,lin,factor,fidelity]
  ring

theorem channel_advantage : 500502063/1000000000 < channelScore witness ∧
    ErasureStar.distinguish (tests (channelScore witness)) < 1 := by
  rw [agrees]
  exact ⟨crosses.1,strict_advantage⟩
end
end FourWitness

