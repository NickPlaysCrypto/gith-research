import Mathlib

/- Finite-dimensional Petz contraction. See the accompanying fidelity record. -/

section PartInterp

/-!
Interpolation of the extreme Petz kernels.  The input and output matrices
are written in their respective density eigenbases, with strictly positive
eigenvalues. The splitting uses a weighted sum so both endpoints are allowed.
-/

noncomputable section
namespace Petz

def wgt (x y s : ℝ) : ℝ := (1+s)/2*(1/(x+s*y)+1/(s*x+y))

def metric {n : Type} [Fintype n] (p : n → ℝ) (X : Matrix n n ℂ) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, wgt (p i) (p j) s * ‖X i j‖^2

namespace Interp

def arithM (x y : ℝ) : ℝ := (x+y)/2

def harmM (x y : ℝ) : ℝ := 2*x*y/(x+y)

def b (s : ℝ) : ℝ := ((1-s)/(1+s))^2

def a (s : ℝ) : ℝ := 1 - b s

private lemma coeffs (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ a s ∧ 0 ≤ b s := by
  have h0 : 0 ≤ (1-s)/(1+s) := div_nonneg (by linarith) (by positivity)
  have h1 : (1-s)/(1+s) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold a b
  exact ⟨by nlinarith, sq_nonneg _⟩

set_option maxHeartbeats 1000000 in
private lemma dual_extreme (x y s : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    wgt x y s * (a s * arithM x y + b s * harmM x y) = 1 := by
  unfold wgt a b arithM harmM
  field_simp
  ring

private lemma wgt_pos (x y s : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    0 < wgt x y s := by
  unfold wgt
  positivity

private lemma scalar_bound (a b m n w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 < m) (hn : 0 < n) (hw : 0 < w) (hd : w * (a*m+b*n) = 1)
    (z t : ℂ) :
    w * ‖(a : ℂ)*z + (b : ℂ)*t‖^2 ≤ a*(‖z‖^2/m) + b*(‖t‖^2/n) := by
  have h := norm_add_le ((a : ℂ)*z) ((b : ℂ)*t)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hw.le).trans ?_
  have aux : (a*‖z‖+b*‖t‖)^2 ≤ (a*m+b*n)*(a*(‖z‖^2/m)+b*(‖t‖^2/n)) := by
    apply sub_nonneg.mp
    rw [show (a*m+b*n)*(a*(‖z‖^2/m)+b*(‖t‖^2/n)) - (a*‖z‖+b*‖t‖)^2 =
        a*b*(n*‖z‖-m*‖t‖)^2/(m*n) by field_simp; ring]
    positivity
  refine (mul_le_mul_of_nonneg_left aux hw.le).trans ?_
  rw [← mul_assoc w, hd, one_mul]

private lemma scalar_attain (a b m n w : ℝ) (_hm : 0 < m) (_hn : 0 < n)
    (hd : w * (a*m+b*n) = 1) (z : ℂ) :
    a*(‖((m*w : ℝ) : ℂ)*z‖^2/m) + b*(‖((n*w : ℝ) : ℂ)*z‖^2/n) =
    w * ‖z‖^2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  calc
    _ = (w*(a*m+b*n)) * (w*‖z‖^2) := by field_simp
    _ = _ := by rw [hd, one_mul]

variable {n : Type} [Fintype n]

def energy (M : ℝ → ℝ → ℝ) (p : n → ℝ) (X : Matrix n n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖^2 / M (p i) (p j)

def part (M : ℝ → ℝ → ℝ) (p : n → ℝ) (X : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ((M (p i) (p j) * wgt (p i) (p j) s : ℝ) : ℂ) * X i j

omit [Fintype n] in
private lemma part_herm (M : ℝ → ℝ → ℝ) (hM : ∀ x y, M x y = M y x)
    (p : n → ℝ) (X : Matrix n n ℂ) (hx : X.IsHermitian) (s : ℝ) :
    (part M p X s).IsHermitian := by
  have hw (x y : ℝ) : wgt x y s = wgt y x s := by
    unfold wgt
    rw [add_comm x (s*y), add_comm (s*x) y, add_comm (1/(s*y+x))]
  ext i j
  simp only [Matrix.conjTranspose_apply, part, Matrix.of_apply, star_mul,
    hx.apply, Complex.star_def, Complex.conj_ofReal]
  rw [hM (p j) (p i), hw (p j) (p i), mul_comm]

private lemma sld_energy (p : n → ℝ) (X : Matrix n n ℂ) :
    energy arithM p X = ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  unfold energy arithM
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [div_div_eq_mul_div, mul_comm]

private lemma rld_energy (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ)
    (hx : X.IsHermitian) :
    energy harmM p X = ∑ i, ∑ j, ‖X i j‖^2 / p i := by
  have aux (i j : n) :
      ‖X i j‖^2 / harmM (p i) (p j) = (‖X i j‖^2 / p i + ‖X j i‖^2 / p j)/2 := by
    have hnorm : ‖X j i‖ = ‖X i j‖ := by
      rw [← hx.apply i j, norm_star]
    rw [hnorm]
    have hi := hp i
    have hj := hp j
    unfold harmM
    field_simp
    ring
  simp_rw [energy, aux, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ‖X j i‖^2 / p j)]
  simp_rw [← Finset.sum_div]
  ring


omit [Fintype n] in
private lemma split (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ)
    (s : ℝ) (hs : 0 ≤ s) :
    ((a s : ℝ) : ℂ) • part arithM p X s + ((b s : ℝ) : ℂ) • part harmM p X s = X := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, part, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul]
  generalize h : X i j = z
  have hw := dual_extreme (p i) (p j) s (hp i) (hp j) hs
  have hw' := congrArg Complex.ofReal hw
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at hw'
  linear_combination z * hw'

private lemma metric_upper (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (Z T : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    metric p (((a s : ℝ) : ℂ) • Z + ((b s : ℝ) : ℂ) • T) s ≤
      a s * energy arithM p Z + b s * energy harmM p T := by
  obtain ⟨ha,hb⟩ := coeffs s hs hs1
  simp only [metric, energy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi := hp i
  have hj := hp j
  exact scalar_bound _ _ _ _ _ ha hb (by unfold arithM; positivity)
    (by unfold harmM; positivity) (wgt_pos _ _ _ hi hj hs)
    (dual_extreme _ _ _ hi hj hs) (Z i j) (T i j)

private lemma metric_attain (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) :
    a s * energy arithM p (part arithM p X s) +
      b s * energy harmM p (part harmM p X s) = metric p X s := by
  simp only [metric, energy, part, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := hp i
  have hj := hp j
  exact scalar_attain _ _ _ _ _ (by unfold arithM; positivity)
    (by unfold harmM; positivity) (dual_extreme _ _ _ hi hj hs) (X i j)

end Interp

open Interp

/-- Endpoint contractions imply contraction at every extreme Petz kernel.
The two hypotheses quantify only over Hermitian matrices. -/
private theorem interpolate {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hherm : ∀ X, X.IsHermitian → (F X).IsHermitian)
    (hsld : ∀ X : Matrix n n ℂ, X.IsHermitian →
      (∑ i, ∑ j, 2 * ‖(F X) i j‖^2 / (q i + q j)) ≤
      ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j))
    (hrld : ∀ X : Matrix n n ℂ, X.IsHermitian →
      (∑ i, ∑ j, ‖(F X) i j‖^2 / q i) ≤ ∑ i, ∑ j, ‖X i j‖^2 / p i)
    (X : Matrix n n ℂ) (hx : X.IsHermitian) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    metric q (F X) s ≤ metric p X s := by
  let Z := part arithM p X s
  let T := part harmM p X s
  have hZ : Z.IsHermitian := part_herm arithM
    (by intro x y; unfold arithM; rw [add_comm]) p X hx s
  have hT : T.IsHermitian := part_herm harmM
    (by intro x y; unfold harmM; rw [add_comm]; ring) p X hx s
  have hsplit : ((a s : ℝ) : ℂ) • F Z + ((b s : ℝ) : ℂ) • F T = F X := by
    rw [← map_smul, ← map_smul, ← map_add, split p hp X s hs]
  obtain ⟨ha,hb⟩ := coeffs s hs hs1
  have hS : energy arithM q (F Z) ≤ energy arithM p Z := by
    rw [sld_energy, sld_energy]
    exact hsld Z hZ
  have hR : energy harmM q (F T) ≤ energy harmM p T := by
    rw [rld_energy q hq _ (hherm T hT), rld_energy p hp _ hT]
    exact hrld T hT
  calc
    _ ≤ a s * energy arithM q (F Z) + b s * energy harmM q (F T) :=
      hsplit ▸ metric_upper q hq (F Z) (F T) s hs hs1
    _ ≤ a s * energy arithM p Z + b s * energy harmM p T :=
      add_le_add (mul_le_mul_of_nonneg_left hS ha) (mul_le_mul_of_nonneg_left hR hb)
    _ = _ := metric_attain p hp X s hs

end Petz
end

end PartInterp

section PartDepol

noncomputable section
namespace Petz
open Finset Matrix ComplexOrder
open scoped Matrix
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private theorem diagEstimate {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i, 0 < p i) (sum : ∑ i, p i = 1) (zero : ∑ i, x i = 0) :
    (a+2*b) * ∑ i, (x i)^2/(a*p i+b) ≤ ∑ i, (x i)^2/p i := by
  classical
  let f := fun i => (1-2*p i)/(a*p i+b)
  have aux : 0 ≤ ∑ i, f i*((x i)^2/p i) := by
    by_cases all : ∀ i, p i ≤ 1/2
    · apply Finset.sum_nonneg
      intro i _
      have hi := hp i
      have hu : 0 ≤ 1-2*p i := by linarith [all i]
      unfold f
      positivity
    push Not at all
    obtain ⟨i,hi⟩ := all
    let m := (2*p i-1)/(a*p i+b)
    let z := x i/p i
    have pi := hp i
    have hm : 0 < m := div_pos (by linarith) (by positivity)
    have pt (j : ι) : -m*z^2*p j - 2*m*z*x j +
        (if i = j then 2*m*z^2*p i else 0) ≤ f j*((x j)^2/p j) := by
      have pj := hp j
      split
      next eq =>
        subst j
        unfold f z m
        field_simp
        exact le_of_eq (by ring)
      next ne =>
        rw [add_zero]
        have cap : p i + p j ≤ 1 := by
          have sm : ∑ k ∈ ({i,j} : Finset ι), p k ≤ ∑ k, p k :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hp k).le
          simpa [ne,sum] using sm
        have mf : m ≤ f j := by
          unfold m f
          exact div_le_div₀ (by linarith) (by linarith) (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_left (show p j ≤ p i by linarith) ha.le])
        apply le_trans _ (mul_le_mul_of_nonneg_right mf
          (show 0 ≤ (x j)^2/p j by positivity))
        field_simp
        nlinarith only [mul_nonneg hm.le (sq_nonneg (z*p j+x j)),
          sq_nonneg (z*p j+x j)]
    have bound := Finset.sum_le_sum (s:=univ) (fun j _ => pt j)
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum,zero,
      Finset.sum_ite_eq,if_pos (mem_univ i)] at bound
    exact le_trans (by nlinarith only [mul_nonneg (show 0 ≤ m*z^2 by positivity) (show 0 ≤ 2*p i-1 by linarith)]) bound
  rw [← sub_nonneg,mul_sum,← sum_sub_distrib]
  have each (i : ι) : (x i)^2/p i - (a+2*b)*((x i)^2/(a*p i+b)) =
      b*(f i*((x i)^2/p i)) := by
    have hi := hp i
    unfold f
    field_simp
    ring
  simp_rw [each]
  rw [← mul_sum]
  exact mul_nonneg hb.le aux

private lemma wgtPositive {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    0 < wgt x y s := by
  unfold wgt
  positivity

private lemma sameWgt {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) : wgt x x s = 1/x := by
  unfold wgt
  field_simp
  ring

/- In a pair of different coordinates the rescaled harmonic mean
   increases. No ordering of x and y or commutation of the tangent is used. -/
private lemma pairWgt {x y a b s : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x+y ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    (a+2*b) * wgt (a*x+b) (a*y+b) s ≤ wgt x y s := by
  let D (v w : ℝ) := s*(v+w) + (s-1)^2 * (v*w/(v+w))
  have identity (v w : ℝ) (hv : 0 < v) (hw : 0 < w) :
      D v w * wgt v w s = (1+s)^2/2 := by
    unfold wgt D
    field_simp
    ring
  have h : (a+2*b)*(x+y) ≤ a*x+b+(a*y+b) := by nlinarith
  have harm : (a+2*b)*(x*y/(x+y)) ≤ (a*x+b)*(a*y+b)/(a*x+b+(a*y+b)) := by
    calc
      _ ≤ ((a*x+b+(a*y+b))/(x+y)) * (x*y/(x+y)) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h) (by positivity)
      _ ≤ _ := by
        field_simp
        linarith only [show 0 ≤ b*(a*(x+y)+b)*(x-y)^2 by positivity]
  have hd : (a+2*b)*D x y ≤ D (a*x+b) (a*y+b) := by
    unfold D
    rw [mul_add,mul_left_comm _ s,mul_left_comm (a+2*b) ((s-1)^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left h hs)
      (mul_le_mul_of_nonneg_left harm (sq_nonneg _))
  have hd0 : 0 < D x y := by
    have he := identity x y hx hy
    exact pos_of_mul_pos_left (he.symm ▸ show 0 < (1+s)^2/2 by positivity) (wgtPositive hx hy hs).le
  apply le_of_mul_le_mul_left _ hd0
  rw [← mul_assoc,mul_comm (D x y),identity _ _ hx hy,
      ← identity (a*x+b) (a*y+b) (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right hd (wgtPositive (by positivity) (by positivity) hs).le

private lemma metric_split (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) :
    metric p X s =
    (∑ i, ‖X i i‖^2 / p i) +
     ∑ i, ∑ j ∈ univ.erase i, wgt (p i) (p j) s * ‖X i j‖^2 := by
  unfold metric
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← sum_erase_add _ _ (mem_univ i)]
  rw [sameWgt (hp i) hs,add_comm,one_div,div_eq_inv_mul]

omit [DecidableEq n] in
private lemma diagComplex (p : n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (X : Matrix n n ℂ) (ht : X.trace = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+2*b) * ∑ i, ‖X i i‖^2/(a*p i+b) ≤ ∑ i, ‖X i i‖^2/p i := by
  have hv : ∑ i, X i i = 0 := ht
  have re : ∑ i, (X i i).re = 0 := by rw [← Complex.re_sum,hv]; rfl
  have im : ∑ i, (X i i).im = 0 := by rw [← Complex.im_sum,hv]; rfl
  have R := diagEstimate p (fun i => (X i i).re) a b ha hb hp h1 re
  have I := diagEstimate p (fun i => (X i i).im) a b ha hb hp h1 im
  simp_rw [Complex.sq_norm,Complex.normSq_apply,← pow_two,add_div,sum_add_distrib,mul_add]
  exact add_le_add R I

private lemma depol (p : n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (X : Matrix n n ℂ) (ht : X.trace = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : ℝ) (hs : 0 ≤ s) :
    (a+2*b) * metric (fun i => a*p i+b) X s ≤ metric p X s := by
  rw [metric_split _ (fun i => by have := hp i; positivity) _ _ hs,
      metric_split p hp _ _ hs, mul_add]
  apply add_le_add (diagComplex p hp h1 X ht ha hb)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hij := (mem_erase.mp hj).1.symm
  have hxy : p i+p j ≤ 1 := by
    have sm : ∑ k ∈ ({i,j} : Finset n), p k ≤ ∑ k, p k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hp k).le
    simpa [hij,h1] using sm
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pairWgt (hp i) (hp j) hxy ha hb hs) (sq_nonneg _)

omit [DecidableEq n] in
private lemma scaleMetric (p : n → ℝ) (X : Matrix n n ℂ) (s a : ℝ) :
    metric p ((a : ℂ) • X) s = a^2 * metric p X s := by
  unfold metric
  simp only [mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def dm (p : n → ℝ) : Matrix n n ℂ := diagonal fun i => (p i : ℂ)

private lemma dmTrace (p : n → ℝ) : (dm p).trace = ↑(∑ i, p i) := by
  simp [dm, Complex.ofReal_sum]

omit [Fintype n] in
private lemma dmPSD (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) : (dm p).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  simpa [Complex.nonneg_iff] using hp i

/-- Uniform spectral floor on the closed state space, including pure states. -/
def FloorOnStates (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (δ : ℝ) : Prop :=
  ∀ A : Matrix n n ℂ, A.PosSemidef → A.trace = 1 → (F A - (δ : ℂ) • (1 : Matrix m m ℂ)).PosSemidef

omit [DecidableEq n] [Fintype m] in
private lemma floorHomogeneous {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {δ : ℝ}
    (hf : FloorOnStates F δ) (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (F A - ((δ : ℂ)*A.trace) • (1 : Matrix m m ℂ)).PosSemidef := by
  by_cases h0 : A.trace = 0
  · rw [(hA.trace_eq_zero_iff).mp h0]
    simp
    exact Matrix.PosSemidef.zero
  have htr := hA.trace_nonneg
  have hi : 0 ≤ A.trace⁻¹ := by
    exact inv_nonneg.mpr htr
  have h := (hf (A.trace⁻¹ • A) (hA.smul hi) (by
    rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ h0])).smul htr
  rwa [map_smul, smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul,
    smul_smul, mul_comm A.trace] at h

omit [DecidableEq n] [Fintype m] in
private lemma floorLower {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {δ b : ℝ}
    (hf : FloorOnStates F δ) (hb : b ≤ δ) : FloorOnStates F b := by
  intro A hA ht
  have ht' : 0 ≤ (δ : ℂ) - b := by simpa using hb
  have h := (hf A hA ht).add ((Matrix.PosSemidef.one : (1 : Matrix m m ℂ).PosSemidef).smul ht')
  rwa [sub_smul, sub_add_sub_cancel] at h

def residual (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (a b : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  (a : ℂ)⁻¹ • (F - (b : ℂ) • (traceLinearMap n ℂ ℂ).smulRight (1 : Matrix m m ℂ))

omit [DecidableEq n] [Fintype m] in
private lemma residual_apply (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (a b : ℝ) (A : Matrix n n ℂ) :
    residual F a b A = (a : ℂ)⁻¹ • (F A - ((b : ℂ)*A.trace) • (1 : Matrix m m ℂ)) := by
  simp [residual,smul_smul,traceLinearMap]

omit [DecidableEq n] [Fintype m] in
private lemma residual_pos (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {a b : ℝ}
    (ha : 0 < a) (hf : FloorOnStates F b)
    (A : Matrix n n ℂ) (hA : A.PosSemidef) : (residual F a b A).PosSemidef := by
  rw [residual_apply]
  exact (floorHomogeneous hf A hA).smul (show 0 ≤ (a : ℂ)⁻¹ by
    rw [← Complex.ofReal_inv]
    simp [Complex.nonneg_iff, ha.le])

omit [DecidableEq n] in
private lemma residual_tp (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {a b : ℝ}
    (ha : 0 < a) (hab : a + Fintype.card m * b = 1)
    (A : Matrix n n ℂ) : (residual F a b A).trace = A.trace := by
  have eq : (a:ℂ) + Fintype.card m * (b:ℂ) = 1 := by exact_mod_cast hab
  have ne : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [residual_apply, trace_smul, smul_eq_mul, trace_sub, htp, trace_smul, trace_one,
    smul_eq_mul]
  field_simp
  linear_combination -A.trace * eq

end Petz
end

end PartDepol

section PartRLD

/-! Kadison's inequality and the right logarithmic derivative metric for positive maps. -/

open Matrix
open scoped ComplexOrder Matrix

namespace Petz

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The first two moments of a spectral resolution, including the identity. -/
private lemma spectralMoments (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    ∃ (r : n → ℝ) (P : n → Matrix n n ℂ),
      (∀ i, (P i).PosSemidef) ∧ (∑ i, P i) = 1 ∧
      (∑ i, (r i : ℂ) • P i) = X ∧
      (∑ i, ((r i : ℂ) * r i) • P i) = X * X := by
  let E : n → Matrix n n ℂ := fun i => diagonal (fun j => if i = j then 1 else 0)
  let U := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hx.eigenvectorUnitary
  have hE (i : n) : (E i).PosSemidef := by
    apply PosSemidef.diagonal
    intro j
    change (0 : ℂ) ≤ if i = j then 1 else 0
    split <;> simp
  have hD (f : n → ℂ) : (∑ i, f i • E i) = diagonal f := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [E, Matrix.sum_apply]
    · simp [E, Matrix.sum_apply, diagonal_apply_ne _ h]
  have hU (f : n → ℂ) : (∑ i, f i • U (E i)) = U (diagonal f) := by
    simpa only [map_sum, map_smul] using congrArg U (hD f)
  have hX : U (diagonal (fun i => (hx.eigenvalues i : ℂ))) = X :=
    hx.spectral_theorem.symm
  refine ⟨hx.eigenvalues, fun i => U (E i), ?_, ?_, hU _ |>.trans hX, ?_⟩
  · exact fun i => (hE i).mul_mul_conjTranspose_same (hx.eigenvectorUnitary : Matrix n n ℂ)
  · simpa using hU (fun _ => 1)
  · rw [hU, ← diagonal_mul_diagonal, map_mul, hX]

omit [Fintype m] [DecidableEq m] in
/-- Positive complex-linear maps send Hermitian matrices to Hermitian matrices. -/
private theorem hermitian_of_positive_map (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (X : Matrix n n ℂ) (hx : X.IsHermitian) : (F X).IsHermitian := by
  obtain ⟨r, P, hp, _, hX, _⟩ := spectralMoments X hx
  rw [← hX, map_sum]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.conjTranspose_smul, (hpos _ (hp i)).isHermitian.eq]
  simp

private lemma kadisonTerm (P Y : Matrix m m ℂ) (hp : P.PosSemidef) (r : ℝ) :
    (((r : ℂ) * r) • P - Yᴴ * ((r : ℂ) • P) - ((r : ℂ) • P) * Y +
        Yᴴ * P * Y).PosSemidef := by
  have h := hp.conjTranspose_mul_mul_same ((r : ℂ) • (1 : Matrix m m ℂ) - Y)
  simp only [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_one, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul] at h ⊢
  convert h using 1
  abel

/-- Kadison's inequality on self-adjoint inputs. Positivity and unitality suffice. -/
private theorem kadison (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef) (hu : F 1 = 1)
    (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    (F (X * X) - F X * F X).PosSemidef := by
  obtain ⟨r, P, hp, h1, hX, hXX⟩ := spectralMoments X hx
  have h1' : (∑ i, F (P i)) = 1 := by rw [← map_sum, h1, hu]
  have hX' : (∑ i, (r i : ℂ) • F (P i)) = F X := by
    simpa only [map_sum, map_smul] using congrArg F hX
  have hXX' : (∑ i, ((r i : ℂ) * r i) • F (P i)) = F (X * X) := by
    simpa only [map_sum, map_smul] using congrArg F hXX
  let M := fun i => ((r i : ℂ) * r i) • F (P i) - (F X)ᴴ * ((r i : ℂ) • F (P i)) -
      ((r i : ℂ) • F (P i)) * F X + (F X)ᴴ * F (P i) * F X
  have hs (s : Finset n) : (∑ i ∈ s, M i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact PosSemidef.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (kadisonTerm _ _ (hpos _ (hp i)) (r i)).add ih
  have h := hs Finset.univ
  simp only [M, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hXX', hX', h1', mul_one] at h
  convert h using 1
  abel

/-- Square-root factors and inverse square-root factors of a faithful diagonal state. -/
private lemma diagFactors (p : n → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ P R : Matrix n n ℂ, P.IsHermitian ∧ R.IsHermitian ∧
      P * R = 1 ∧ R * P = 1 ∧
      P * P = diagonal (fun i => (p i : ℂ)) ∧
      R * R = diagonal (fun i => (p i : ℂ)⁻¹) := by
  let d : n → ℂ := fun i => (Real.sqrt (p i) : ℂ)
  have h (i : n) : d i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hp i))
  have hs (i : n) : d i * d i = (p i : ℂ) := by
    simp only [d, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hp i).le]
  refine ⟨diagonal d, diagonal (fun i => (d i)⁻¹), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    exact funext (fun i => by simp [d])
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    exact funext (fun i => by simp [d])
  · simp [diagonal_mul_diagonal, h]
  · simp [diagonal_mul_diagonal, h]
  · simp [diagonal_mul_diagonal, hs]
  · simp only [diagonal_mul_diagonal, ← mul_inv, hs]

/-- Apply Kadison after normalizing the map by the square roots of the two states. -/
private theorem weighted_kadison (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hstate : F (diagonal (fun i => (p i : ℂ))) = diagonal (fun i => (q i : ℂ)))
    (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    (F (X * diagonal (fun i => (p i : ℂ)⁻¹) * X) -
      F X * diagonal (fun i => (q i : ℂ)⁻¹) * F X).PosSemidef := by
  obtain ⟨P, R, hP, hR, hPR, hRP, hPP, hRR⟩ := diagFactors p hp
  obtain ⟨Q, S, hQ, hS, hQS, hSQ, hQQ, hSS⟩ := diagFactors q hq
  let G : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun A => S * F (P * A * P) * S
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }
  have hg (A : Matrix n n ℂ) (ha : A.PosSemidef) : (G A).PosSemidef := by
    have h1 := ha.conjTranspose_mul_mul_same P
    rw [hP.eq] at h1
    have h2 := (hpos _ h1).conjTranspose_mul_mul_same S
    rw [hS.eq] at h2
    exact h2
  have hu : G 1 = 1 := by
    change S * F (P * 1 * P) * S = 1
    rw [mul_one, hPP, hstate, ← hQQ, ← mul_assoc, hSQ, one_mul, hQS]
  have hy := isHermitian_conjTranspose_mul_mul R hx
  rw [hR.eq] at hy
  have h := (kadison G hg hu _ hy).conjTranspose_mul_mul_same Q
  rw [hQ.eq] at h
  have hPR' (A : Matrix n n ℂ) : P * (R * A) = A := by
    rw [← mul_assoc, hPR, one_mul]
  have hQS' (A : Matrix m m ℂ) : Q * (S * A) = A := by
    rw [← mul_assoc, hQS, one_mul]
  change (Q * (S * F (P * (R * X * R * (R * X * R)) * P) * S -
    S * F (P * (R * X * R) * P) * S * (S * F (P * (R * X * R) * P) * S)) * Q).PosSemidef at h
  rw [← hRR, ← hSS]
  simpa only [mul_sub, sub_mul, mul_assoc, hPR', hRP, hQS', hSQ, mul_one] using h

/-- Entrywise expression for the RLD quadratic form in the eigenbasis of its state. -/
private theorem rld_trace (p : n → ℝ) (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    (X * diagonal (fun i => (p i : ℂ)⁻¹) * X).trace =
      ((∑ i, ∑ j, ‖X i j‖ ^ 2 / p i : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, diag_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, ← hx.apply j i, Complex.star_def, ← mul_assoc, Complex.mul_conj, Complex.ofReal_div,
    Complex.sq_norm, div_eq_mul_inv]

/-- RLD contraction for any positive trace-preserving map, on Hermitian tangent matrices.
    Neither complete positivity nor a tracelessness assumption is needed. -/
private theorem rld_contraction (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (htp : ∀ A, (F A).trace = A.trace)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hstate : F (diagonal (fun i => (p i : ℂ))) = diagonal (fun i => (q i : ℂ)))
    (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    (∑ i, ∑ j, ‖F X i j‖ ^ 2 / q i) ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 / p i := by
  have h := (weighted_kadison F hpos p q hp hq hstate X hx).trace_nonneg
  rw [Matrix.trace_sub, htp, rld_trace p X hx,
    rld_trace q (F X) (hermitian_of_positive_map F hpos X hx), sub_nonneg] at h
  exact (Complex.le_def.mp h).1

end Petz

end PartRLD

section PartSLD

/-! SLD contraction for positive trace-preserving maps in diagonal state bases. -/

namespace Petz

open Matrix
open scoped ComplexOrder MatrixOrder

section Dual

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The trace adjoint of a complex linear map. -/
private noncomputable def sldDual (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun D := Matrix.of fun i j => (F (single j i 1) * D).trace
  map_add' D E := by ext i j : 1; simp [mul_add]
  map_smul' c D := by ext i j : 1; simp

private lemma sldDual_pair (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix n n ℂ) (D : Matrix m m ℂ) :
    (X * sldDual F D).trace = (F X * D).trace := by
  rw [matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trace_single_mul]
  change X i j • (F (single i j 1) * D).trace = _
  rw [← trace_smul, ← smul_mul_assoc, ← map_smul, smul_single, smul_eq_mul, mul_one]

private lemma sldDual_one (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) : sldDual F 1 = 1 := by
  apply ext_iff_trace_mul_left.mpr
  intro X
  rw [sldDual_pair, mul_one, htp, mul_one]

private lemma sldDual_herm (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    {D : Matrix m m ℂ} (hD : D.IsHermitian) : (sldDual F D).IsHermitian := by
  let G := PositiveLinearMap.mk₀ F (fun A h ↦ (hpos A h.posSemidef).nonneg)
  have hstar (X : Matrix n n ℂ) : F Xᴴ = (F X)ᴴ := map_star G X
  apply Matrix.IsHermitian.ext
  intro i j
  change star (F (single i j 1) * D).trace = (F (single j i 1) * D).trace
  rw [← trace_conjTranspose, conjTranspose_mul, hD.eq, ← hstar, trace_mul_comm]
  simp

omit [DecidableEq n] in
private lemma sldTrace_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [Finset.mul_sum, trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact hA.dotProduct_mulVec_nonneg _

private lemma sldDual_pos (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (D : Matrix m m ℂ) (hD : D.PosSemidef) : (sldDual F D).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨sldDual_herm F hpos hD.isHermitian, ?_⟩
  intro x
  have h := sldTrace_nonneg (hpos _ (posSemidef_vecMulVec_self_star x)) hD
  rwa [← sldDual_pair, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h

end Dual

section Variational

variable {n : Type} [Fintype n] [DecidableEq n]

private noncomputable def sldOpt (p : n → ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => 2 * X i j / ↑(p i + p j)

omit [Fintype n] [DecidableEq n] in
private lemma sldOpt_herm (p : n → ℝ) {X : Matrix n n ℂ} (hx : X.IsHermitian) :
    (sldOpt p X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [sldOpt, of_apply, star_div₀, star_mul', hx.apply, star_ofNat, Complex.star_def,
    Complex.conj_ofReal]
  rw [add_comm (p j)]

/-- The witness solves the anticommutator equation. -/
private lemma sldOpt_eq (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    diagonal (fun i => (p i : ℂ)) * sldOpt p X +
    sldOpt p X * diagonal (fun i => (p i : ℂ)) = X + X := by
  ext i j : 1
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, sldOpt, of_apply]
  have h : (↑(p i + p j) : ℂ) ≠ 0 := by exact_mod_cast (add_pos (hp i) (hp j)).ne'
  field_simp
  push_cast
  ring

omit [DecidableEq n] in
private lemma sldOpt_trace (p : n → ℝ) {X : Matrix n n ℂ} (hx : X.IsHermitian) :
    (X * sldOpt p X).trace.re = ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  simp only [trace, diag_apply, mul_apply, Complex.re_sum, sldOpt, of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hx.apply j i, add_comm (p j), ← mul_div_assoc, mul_left_comm, Complex.star_def,
    Complex.mul_conj, Complex.sq_norm]
  norm_cast

/-- Dual formulation with equality at the SLD. -/
private lemma sldOpt_pair (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X D : Matrix n n ℂ) :
    2 * (X * D).trace.re =
      (diagonal (fun i => (p i : ℂ)) * (sldOpt p X * D)).trace.re +
      (diagonal (fun i => (p i : ℂ)) * (D * sldOpt p X)).trace.re := by
  have h := congrArg (fun Y : Matrix n n ℂ => (Y * D).trace.re) (sldOpt_eq p hp X)
  simp only [add_mul, trace_add, Complex.add_re] at h
  rw [Matrix.mul_assoc, Matrix.mul_assoc (sldOpt p X),
    ← trace_mul_cycle' (diagonal (fun i => (p i : ℂ))) D (sldOpt p X)] at h
  linarith

end Variational

section Estimate

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma sld_weight_nonneg (p : n → ℝ) (hp : ∀ i, 0 < p i)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ (diagonal (fun i => (p i : ℂ)) * A).trace.re := by
  have hp' : (diagonal (fun i => (p i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0 : ℂ) ≤ (p i : ℂ)
      exact_mod_cast (hp i).le)
  exact (Complex.nonneg_iff.mp (sldTrace_nonneg hp' hA)).1

private lemma sld_eval (p : n → ℝ) (hp : ∀ i, 0 < p i)
    {X : Matrix n n ℂ} (hx : X.IsHermitian) :
    (diagonal (fun i => (p i : ℂ)) * (sldOpt p X * sldOpt p X)).trace.re =
      ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  rw [← sldOpt_trace p hx]
  linarith [sldOpt_pair p hp X (sldOpt p X)]

private lemma sld_bound (p : n → ℝ) (hp : ∀ i, 0 < p i)
    {X D : Matrix n n ℂ} (hx : X.IsHermitian) (hD : D.IsHermitian) :
    2 * (X * D).trace.re - (diagonal (fun i => (p i : ℂ)) * (D * D)).trace.re ≤
      ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  have hsq := posSemidef_conjTranspose_mul_self (sldOpt p X - D)
  rw [((sldOpt_herm p hx).sub hD).eq] at hsq
  have h := sld_weight_nonneg p hp hsq
  simp only [sub_mul, mul_sub, trace_sub, Complex.sub_re] at h
  rw [sldOpt_pair p hp X D, ← sld_eval p hp hx]
  linarith

end Estimate

/-- The symmetric logarithmic derivative metric contracts. The input and output states
are expressed in their respective eigenbases. No normalization or tracelessness is needed. -/
private theorem sld_contraction {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (htp : ∀ A, (F A).trace = A.trace)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hmap : F (diagonal (fun i => (p i : ℂ))) = diagonal (fun j => (q j : ℂ)))
    (X : Matrix n n ℂ) (hx : X.IsHermitian) (hy : (F X).IsHermitian) :
    (∑ i, ∑ j, 2 * ‖(F X) i j‖^2 / (q i + q j)) ≤
      ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  let D := sldOpt q (F X)
  have hD : D.IsHermitian := sldOpt_herm q hy
  have hk := kadison (sldDual F) (sldDual_pos F hpos) (sldDual_one F htp) D hD
  have hn := sld_weight_nonneg p hp hk
  rw [mul_sub, trace_sub, Complex.sub_re, sldDual_pair, hmap] at hn
  have hi := sld_bound p hp hx (sldDual_herm F hpos hD)
  rw [sldDual_pair] at hi
  unfold D at hn hi
  rw [sld_eval q hq hy] at hn
  rw [sldOpt_trace q hy] at hi
  linarith

end Petz

end PartSLD

section PartEnvelope

/-! A common contraction bound for SLD and RLD extends to every extreme kernel
on the traceless Hermitian tangent space. -/

namespace Petz

open Interp

/-- Each optimal part preserves the diagonal and hence the trace of the tangent. -/
private lemma part_trace {n : Type} [Fintype n]
    (M : ℝ → ℝ → ℝ) (hM : ∀ x, 0 < x → M x x = x)
    (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (part M p X s).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, part, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hp i
  have heq : p i * wgt (p i) (p i) s = 1 := by
    unfold wgt
    field_simp
    ring
  rw [hM _ hi, heq, Complex.ofReal_one, one_mul]

/-- A fixed bound valid for both endpoint metrics is valid on the entire extreme
family at the same input and output states. -/
private theorem traceless_envelope {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (L : ℝ) (hL : 0 ≤ L)
    (hherm : ∀ X, X.IsHermitian → (F X).IsHermitian)
    (hsld : ∀ X : Matrix n n ℂ, X.IsHermitian → X.trace = 0 →
      (∑ i, ∑ j, 2 * ‖(F X) i j‖^2 / (q i + q j)) ≤
      L * (∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j)))
    (hrld : ∀ X : Matrix n n ℂ, X.IsHermitian → X.trace = 0 →
      (∑ i, ∑ j, ‖(F X) i j‖^2 / q i) ≤ L * (∑ i, ∑ j, ‖X i j‖^2 / p i))
    (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    metric q (F X) s ≤ L * metric p X s := by
  let Z := part arithM p X s
  let T := part harmM p X s
  have hZ : Z.IsHermitian := part_herm arithM
    (by intro x y; unfold arithM; rw [add_comm]) p X hx s
  have hT : T.IsHermitian := part_herm harmM
    (by intro x y; unfold harmM; rw [add_comm]; ring) p X hx s
  have hz0 : Z.trace = 0 := (part_trace arithM
    (by intro x _; unfold arithM; ring) p hp X s hs).trans ht
  have ht0 : T.trace = 0 := (part_trace harmM
    (by intro x h; unfold harmM; field_simp; ring) p hp X s hs).trans ht
  have hsplit : ((a s : ℝ) : ℂ) • F Z + ((b s : ℝ) : ℂ) • F T = F X := by
    rw [← map_smul, ← map_smul, ← map_add, split p hp X s hs]
  obtain ⟨ha,hb⟩ := coeffs s hs hs1
  have hS : energy arithM q (F Z) ≤ L * energy arithM p Z := by
    rw [sld_energy, sld_energy]
    exact hsld Z hZ hz0
  have hR : energy harmM q (F T) ≤ L * energy harmM p T := by
    rw [rld_energy q hq _ (hherm T hT), rld_energy p hp _ hT]
    exact hrld T hT ht0
  calc
    _ ≤ a s * energy arithM q (F Z) + b s * energy harmM q (F T) :=
      hsplit ▸ metric_upper q hq (F Z) (F T) s hs hs1
    _ ≤ a s * (L * energy arithM p Z) + b s * (L * energy harmM p T) :=
      add_le_add (mul_le_mul_of_nonneg_left hS ha) (mul_le_mul_of_nonneg_left hR hb)
    _ = L * (a s * energy arithM p Z + b s * energy harmM p T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (metric_attain p hp X s hs).le hL

end Petz

end PartEnvelope

section PartInvariant

/-! Independence of the extreme Petz quadratic forms from the choice of eigenbasis. -/

namespace Petz

open Matrix
open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

private noncomputable def weighted (p : n → ℝ) (X : Matrix n n ℂ) (s : ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => (wgt (p i) (p j) s : ℂ) * X i j

omit [DecidableEq n] in
private lemma metric_trace (p : n → ℝ) (X : Matrix n n ℂ) (s : ℝ) :
    (metric p X s : ℂ) = (weighted p X s * Xᴴ).trace := by
  simp only [metric, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    trace, diag_apply, Matrix.mul_apply, weighted, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def, mul_assoc, Complex.mul_conj']

private lemma weighted_conjugate (p q : n → ℝ) (U : Matrix n n ℂ)
    (h : U * diagonal (fun i => (p i : ℂ)) = diagonal (fun i => (q i : ℂ)) * U)
    (X : Matrix n n ℂ) (s : ℝ) :
    weighted q (U * X * Uᴴ) s = U * weighted p X s * Uᴴ := by
  have support (i j : n) (hij : U i j ≠ 0) : q i = p j := by
    have hentry := congrArg (fun M : Matrix n n ℂ => M i j) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    rw [mul_comm (U i j)] at hentry
    exact Complex.ofReal_injective (mul_right_cancel₀ hij hentry.symm)
  ext i j : 1
  simp only [weighted, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hil : U i l = 0
  · simp [hil]
  by_cases hjk : U j k = 0
  · simp [hjk]
  rw [support i l hil, support j k hjk]
  ring

/-- Any unitary intertwining two diagonal state matrices preserves the metric.
The spectrum may have multiplicity, and the tangent may be an arbitrary matrix. -/
private theorem metric_conjugate (p q : n → ℝ) (U : Matrix n n ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : U * diagonal (fun i => (p i : ℂ)) = diagonal (fun i => (q i : ℂ)) * U)
    (X : Matrix n n ℂ) (s : ℝ) :
    metric q (U * X * Uᴴ) s = metric p X s := by
  apply Complex.ofReal_injective
  rw [metric_trace, metric_trace, weighted_conjugate p q U h, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_mul, ← Matrix.mul_assoc _ U,
    Matrix.mul_assoc _ Uᴴ U, hu, mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc U]
  exact Matrix.trace_units_conj ⟨U, Uᴴ, hv, hu⟩ (weighted p X s * Xᴴ)

end Petz

end PartInvariant

section PartBound

noncomputable section
namespace Petz
open Finset Matrix ComplexOrder Filter Topology
open scoped Matrix
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def cap (d : ℕ) (δ : ℝ) := (1-(d : ℝ)*δ)^2 / (1-(d : ℝ)*δ+2*δ)

private lemma cap_nonneg {d : ℕ} {δ : ℝ} (hd : 0 < δ) (h : d * δ ≤ 1) : 0 ≤ cap d δ := by
  have h0 : 0 ≤ 1 - d * δ := by linarith
  unfold cap
  positivity

private lemma cap_strict {d : ℕ} {δ : ℝ} (hd : 0 < δ) (h : d * δ ≤ 1) : cap d δ < 1 := by
  have h0 : 0 ≤ 1 - d * δ := by linarith
  apply (div_lt_iff₀ (show 0 < 1 - d * δ+2*δ by positivity)).mpr
  nlinarith [mul_nonneg h0 (show 0 ≤ d * δ by positivity)]

private theorem extremal_mono (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef) (htp : ∀ A, (F A).trace = A.trace)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hmap : F (dm p) = dm q) (X : Matrix n n ℂ) (hx : X.IsHermitian)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    metric q (F X) s ≤ metric p X s := by
  have herm := hermitian_of_positive_map F hpos
  exact interpolate F p q hp hq herm
    (fun A hA => sld_contraction F hpos htp p q hp hq hmap A hA (herm A hA))
    (rld_contraction F hpos htp p q hp hq hmap) X hx s hs hs1

omit [Fintype m] in
private lemma dmFloor (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    {δ : ℝ} (hf : FloorOnStates F δ) (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) (hmap : F (dm p) = dm q) (i : m) : δ ≤ q i := by
  have H := hf (dm p) (dmPSD p fun i => (hp i).le) (by rw [dmTrace,h1]; norm_num)
  rw [hmap] at H
  have e := H.diag_nonneg (i:=i)
  simpa [dm] using e

private lemma lowerSlack {d : ℕ} {b δ : ℝ} (hd : d * δ ≤ 1) (h : b < δ) :
    0 < 1 - d*b := by
  by_cases h0 : d = 0
  · simp [h0]
  have ht : 0 < (d:ℝ) := by positivity
  nlinarith

private lemma withSlack (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hf : FloorOnStates F δ)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hmap : F (dm p) = dm q) (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hbδ : b < δ)
    (hab : a + Fintype.card m * b = 1) :
    (a+2*b) * metric q (F X) s ≤ a^2 * metric p X s := by
  let G := residual F a b
  let r := fun i => (q i - b)/a
  have hr : ∀ i, 0 < r i := fun i => div_pos
    (sub_pos.mpr (lt_of_lt_of_le hbδ (dmFloor F hf p q hp h1 hmap i))) ha
  have qr : q = fun i => a*r i+b := by
    funext i
    unfold r
    field_simp
    ring
  have mapG : G (dm p) = dm r := by
    rw [show G = residual F a b from rfl,residual_apply,hmap,dmTrace,h1]
    ext i j : 1
    by_cases e : i = j
    · subst j
      simp [dm, r,div_eq_inv_mul]
    · simp [dm, e]
  have pos := residual_pos F ha (floorLower hf hbδ.le)
  have tp := residual_tp F htp ha hab
  have rt : ∑ i, r i = 1 := by
    have eq := tp (dm p)
    rw [mapG,dmTrace,dmTrace,h1] at eq
    exact Complex.ofReal_injective eq
  have zt : (G X).trace = 0 := (tp X).trans ht
  have gz : F X = (a : ℂ) • G X := by
    have ne : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp [G,residual_apply,ht,smul_smul,ne]
  have hmono := extremal_mono G pos tp p r hp hr mapG X hx s hs hs1
  have hdep := depol r hr rt (G X) zt ha hb s hs
  rw [qr,gz,scaleMetric,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hdep.trans hmono) (sq_nonneg _)

/-- Use the strict residual at each b < δ and pass to the polynomial limit.
This includes d δ = 1 and residuals whose own output can be singular at b = δ. -/
private theorem extremal_bound (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ)
    (hd : Fintype.card m * δ ≤ 1) (hf : FloorOnStates F δ)
    (p : n → ℝ) (q : m → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hmap : F (dm p) = dm q) (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    metric q (F X) s ≤ cap (Fintype.card m) δ * metric p X s := by
  let d : ℝ := Fintype.card m
  have hden : 0 < 1-d*δ+2*δ := by dsimp [d]; linarith
  unfold cap
  rw [div_mul_eq_mul_div,le_div_iff₀ hden,mul_comm (metric q (F X) s)]
  have left : Continuous (fun b : ℝ => (1-d*b+2*b)*metric q (F X) s) := by fun_prop
  have right : Continuous (fun b : ℝ => (1-d*b)^2 * metric p X s) := by fun_prop
  refine le_of_tendsto_of_tendsto (left.continuousWithinAt (x:=δ) (s:=Set.Iio δ))
    (right.continuousWithinAt (x:=δ) (s:=Set.Iio δ)) ?_
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hδ : Set.Ioi 0 ∈ 𝓝 δ).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Iio δ))] with b hb hb0
  exact withSlack F htp hf p q hp h1 hmap X hx ht s hs hs1
    (lowerSlack hd hb) hb0 hb (by ring)

end Petz
end

end PartBound

section PartFaithful

/-! A strictly positive output on every state gives a uniform spectral floor. -/

namespace Petz

open Matrix
open scoped ComplexOrder Matrix MatrixOrder

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma state_gram {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix n n ℂ, A = Bᴴ * B := by
  simpa only [star_eq_conjTranspose] using
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg)

open scoped Matrix.Norms.Frobenius

private lemma gram_trace (B : Matrix n n ℂ) :
    (Bᴴ * B).trace = (‖B‖^2 : ℝ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', Real.rpow_two, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_comm

/-- The full state space is a compact image of the Frobenius unit sphere.
In particular this does not discard rank-deficient density matrices. -/
private theorem compact_states :
    IsCompact {A : Matrix n n ℂ | A.PosSemidef ∧ A.trace = 1} := by
  have hset : {A : Matrix n n ℂ | A.PosSemidef ∧ A.trace = 1} =
      (fun B : Matrix n n ℂ => Bᴴ * B) '' Metric.sphere 0 1 := by
    ext A
    constructor
    · rintro ⟨hA, ht⟩
      obtain ⟨B, rfl⟩ := state_gram hA
      refine ⟨B, ?_, rfl⟩
      rw [gram_trace] at ht
      have hn : ‖B‖^2 = 1 := by exact_mod_cast ht
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg B]
    · rintro ⟨B, hB, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hB
      exact ⟨posSemidef_conjTranspose_mul_self B, by simp [gram_trace, hB]⟩
  rw [hset]
  exact (isCompact_sphere 0 1).image
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)

private lemma floor_of_rayleigh {Y : Matrix m m ℂ} (hY : Y.IsHermitian) {δ : ℝ}
    (h : ∀ v : EuclideanSpace ℂ m, ‖v‖ = 1 →
      δ ≤ (star (v : m → ℂ) ⬝ᵥ (Y *ᵥ (v : m → ℂ))).re) :
    (Y - (δ : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  have herm : (Y - (δ : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
    apply hY.sub
    simp [Matrix.IsHermitian]
  apply herm.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  rw [herm.eigenvalues_eq i]
  let v := herm.eigenvectorBasis i
  have hv : ‖v‖ = 1 := herm.eigenvectorBasis.orthonormal.1 i
  have hdot : star (v : m → ℂ) ⬝ᵥ (v : m → ℂ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hv]
    simp
  change 0 ≤ (star (v : m → ℂ) ⬝ᵥ
    ((Y - (δ : ℂ) • (1 : Matrix m m ℂ)) *ᵥ (v : m → ℂ))).re
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hdot,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
  exact sub_nonneg.mpr (h v hv)

/-- In finite dimensions, pointwise faithfulness on every state is uniform. -/
theorem floor_of_faithful (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hfaithful : ∀ A : Matrix n n ℂ, A.PosSemidef → A.trace = 1 → (F A).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ FloorOnStates F δ := by
  let f : Matrix n n ℂ × EuclideanSpace ℂ m → ℝ := fun z =>
    (star (z.2 : m → ℂ) ⬝ᵥ (F z.1 *ᵥ (z.2 : m → ℂ))).re
  have hf : Continuous f := by
    have hx : Continuous (fun z : Matrix n n ℂ × EuclideanSpace ℂ m => (z.2 : m → ℂ)) :=
      (PiLp.continuous_ofLp 2 _).comp continuous_snd
    exact Complex.continuous_re.comp (hx.star.dotProduct
      ((F.continuous_of_finiteDimensional.comp continuous_fst).matrix_mulVec hx))
  have hc := (compact_states (n := n)).prod (isCompact_sphere (0 : EuclideanSpace ℂ m) 1)
  have hp : ∀ z ∈ {A : Matrix n n ℂ | A.PosSemidef ∧ A.trace = 1} ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ m) 1, 0 < f z := by
    rintro ⟨A,v⟩ ⟨⟨hA,ht⟩,hv⟩
    have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv'
    exact (hfaithful A hA ht).re_dotProduct_pos ((WithLp.ofLp_eq_zero 2).ne.mpr hv0)
  obtain ⟨δ, hδ, hlow⟩ := hc.exists_forall_le' hf.continuousOn hp
  refine ⟨δ, hδ, ?_⟩
  intro A hA ht
  apply floor_of_rayleigh (hfaithful A hA ht).isHermitian
  intro v hv
  exact hlow (A,v) ⟨⟨hA,ht⟩, by simpa [Metric.mem_sphere] using hv⟩

end Petz

end PartFaithful

section PartMixture

/-! Integrating the Petz extreme family over arbitrary Borel probability measures.
For a faithful state the weights are continuous on the entire closed interval,
including both endpoint atoms. -/

noncomputable section
namespace Petz

open MeasureTheory

abbrev Kernel : Type := Set.Icc (0 : ℝ) 1
abbrev Mix := ProbabilityMeasure Kernel

variable {n m : Type} [Fintype n] [Fintype m]

/-- The quadratic form of a mixture, in a density eigenbasis. -/
def mixed (μ : Mix) (p : n → ℝ) (X : Matrix n n ℂ) : ℝ :=
  ∫ s : Kernel, metric p X s ∂(μ : Measure Kernel)

/-- The scalar Petz kernel given by the same probability measure. -/
def kappa (μ : Mix) (t : ℝ) : ℝ :=
  ∫ s : Kernel, wgt t 1 s ∂(μ : Measure Kernel)

def pointMix (s : Kernel) : Mix := ⟨Measure.dirac s, by infer_instance⟩

@[simp]
private lemma mixed_point (s : Kernel) (p : n → ℝ) (X : Matrix n n ℂ) :
    mixed (pointMix s) p X = metric p X s :=
  integral_dirac (fun r : Kernel => metric p X r) s

private lemma mixed_const (μ : Mix) (p : n → ℝ) (X : Matrix n n ℂ) (c : ℝ)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, metric p X s = c) :
    mixed μ p X = c :=
  integral_eq_const (Filter.Eventually.of_forall fun s : Kernel => h s s.property)

@[simp]
private lemma mixed_zero (μ : Mix) (p : n → ℝ) : mixed μ p 0 = 0 :=
  mixed_const μ p 0 0 (by intro s _; simp [metric])

private lemma wgt_integrable (μ : Mix) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun s : Kernel => wgt x y s) (μ : Measure Kernel) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold wgt
  refine Continuous.mul (by fun_prop) (Continuous.add ?_ ?_)
  · refine Continuous.div₀ continuous_const (by fun_prop) fun s => ?_
    have h := s.property.1
    positivity
  · refine Continuous.div₀ continuous_const (by fun_prop) fun s => ?_
    have h := s.property.1
    positivity

private lemma metric_integrable (μ : Mix) (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    Integrable (fun s : Kernel => metric p X s) (μ : Measure Kernel) := by
  unfold metric
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (wgt_integrable μ (hp i) (hp j)).mul_const _

/-- A common bound at every extreme kernel holds for every mixture. -/
private theorem mixed_mono (μ : Mix) (p : n → ℝ) (q : m → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (X : Matrix n n ℂ) (Y : Matrix m m ℂ) (L : ℝ)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, metric q Y s ≤ L * metric p X s) :
    mixed μ q Y ≤ L * mixed μ p X := by
  unfold mixed
  rw [← integral_const_mul]
  exact integral_mono (metric_integrable μ q hq Y) ((metric_integrable μ p hp X).const_mul L)
    (fun s => h s s.property)

private theorem mixed_pos (μ : Mix) (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix n n ℂ) (hX : X ≠ 0) : 0 < mixed μ p X := by
  have hne : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hne
  have hpos (s : Kernel) : 0 < metric p X s := by
    have hnn (u v : n) : 0 ≤ wgt (p u) (p v) s * ‖X u v‖^2 :=
      mul_nonneg (wgtPositive (hp u) (hp v) s.property.1).le (sq_nonneg _)
    refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ => hnn u v)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun v _ => hnn i v)
        ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos (wgtPositive (hp i) (hp j) s.property.1) (pow_pos (norm_pos_iff.mpr hij) 2)
  apply (integral_pos_iff_support_of_nonneg (fun s => (hpos s).le)
    (metric_integrable μ p hp X)).mpr
  rw [Function.support_eq_univ (fun s => (hpos s).ne'), measure_univ]
  exact zero_lt_one

private lemma wgt_ratio {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    wgt x y s = wgt (x/y) 1 s / y := by
  unfold wgt
  field_simp

/-- The integral of the extreme quadratic forms equals the matrix-entry formula
for the integrated scalar kernel, with the second eigenvalue in the denominator. -/
theorem mixed_iff (μ : Mix) (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix n n ℂ) :
    mixed μ p X = ∑ i, ∑ j, (kappa μ (p i / p j) / p j) * ‖X i j‖^2 := by
  have h (i j : n) : Integrable
      (fun s : Kernel => wgt (p i) (p j) s * ‖X i j‖^2) (μ : Measure Kernel) :=
    (wgt_integrable μ (hp i) (hp j)).mul_const _
  unfold mixed metric
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold kappa
  rw [integral_mul_const, ← integral_div]
  exact congrArg (· * ‖X i j‖^2) (integral_congr_ae (Filter.Eventually.of_forall fun s : Kernel =>
    wgt_ratio (hp i) (hp j) s.property.1))

end Petz
end

end PartMixture

section PartFrames

noncomputable section
namespace Petz
open Matrix ComplexOrder
open scoped Matrix

/-- A faithful density matrix, with no choice of diagonalizing frame in the data. -/
structure State (n : Type) [Fintype n] where
  rho : Matrix n n ℂ
  pd : rho.PosDef
  normalized : rho.trace = 1

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
abbrev Frame (n : Type) [Fintype n] [DecidableEq n] := unitary (Matrix n n ℂ)

def turn (U : Frame n) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := U.val * X * U.valᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

private lemma turn_eq (U : Frame n) (X : Matrix n n ℂ) :
    turn U X = U.val * X * U.valᴴ := rfl

private lemma turn_inv (U : Frame n) (X : Matrix n n ℂ) : turn (star U) (turn U X) = X := by
  change U.valᴴ * (U.val * X * U.valᴴ) * U.valᴴᴴ = X
  have e : U.valᴴ * U.val = 1 := U.property.1
  rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,e,
    one_mul,Matrix.mul_assoc,e,mul_one]

private lemma turn_back (U : Frame n) (X : Matrix n n ℂ) : turn U (turn (star U) X) = X := by
  simpa only [star_star] using turn_inv (star U) X

private lemma turn_zero_iff (U : Frame n) (X : Matrix n n ℂ) : turn U X = 0 ↔ X = 0 :=
  ⟨fun h => by rw [← turn_inv U X, h, map_zero], fun h => by rw [h, map_zero]⟩

private lemma turn_one (U : Frame n) : turn U 1 = 1 := by
  rw [turn_eq,mul_one]
  exact U.property.2

private lemma turn_trace (U : Frame n) (X : Matrix n n ℂ) : (turn U X).trace = X.trace := by
  have e : U.valᴴ * U.val = 1 := U.property.1
  rw [turn_eq,trace_mul_cycle,e,one_mul]

private lemma turn_psd (U : Frame n) (X : Matrix n n ℂ) (h : X.PosSemidef) :
    (turn U X).PosSemidef := h.mul_mul_conjTranspose_same U.val

private lemma turn_herm (U : Frame n) (X : Matrix n n ℂ) (h : X.IsHermitian) :
    (turn U X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [turn_eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

def State.eig (R : State n) : n → ℝ := R.pd.isHermitian.eigenvalues
def State.frame (R : State n) : Frame n := R.pd.isHermitian.eigenvectorUnitary

private lemma State.positive (R : State n) : ∀ i, 0 < R.eig i := R.pd.eigenvalues_pos

private lemma State.spec (R : State n) : turn R.frame (dm R.eig) = R.rho := by
  have e := R.pd.isHermitian.spectral_theorem
  rw [RCLike.ofReal_eq_complex_ofReal] at e
  exact e.symm

private lemma State.sum_eq (R : State n) : ∑ i, R.eig i = 1 := by
  apply Complex.ofReal_injective
  rw [← dmTrace,← turn_trace R.frame,R.spec,R.normalized,Complex.ofReal_one]

def State.ofDiag (p : n → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) : State n :=
  ⟨dm p, Matrix.posDef_diagonal_iff.mpr (fun i => by simpa using hp i),
    by rw [dmTrace,hs,Complex.ofReal_one]⟩

def State.coord (R : State n) := turn (star R.frame)

private lemma State.diag (R : State n) : R.coord R.rho = dm R.eig :=
  R.spec ▸ turn_inv R.frame (dm R.eig)

def inFrames (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (U : Frame n) (V : Frame m) :=
  (turn (star V)).comp (F.comp (turn U))

private lemma frames_tp (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) (U : Frame n) (V : Frame m) (A : Matrix n n ℂ) :
    (inFrames F U V A).trace = A.trace := by
  simp only [inFrames,LinearMap.comp_apply,turn_trace,htp]

private lemma frames_floor (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {δ : ℝ}
    (hf : FloorOnStates F δ) (U : Frame n) (V : Frame m) : FloorOnStates (inFrames F U V) δ := by
  intro A hA ht
  have h := turn_psd (star V) _ (hf _ (turn_psd U A hA) ((turn_trace U A).trans ht))
  rw [map_sub,map_smul,turn_one] at h
  exact h

private lemma frames_map (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (R : State n) (S : State m)
    (hf : F R.rho = S.rho) :
    inFrames F R.frame S.frame (dm R.eig) = dm S.eig := by
  change S.coord (F (turn R.frame (dm R.eig))) = _
  rw [R.spec,hf,S.diag]

private lemma frames_apply (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (R : State n) (S : State m)
    (X : Matrix n n ℂ) : inFrames F R.frame S.frame (R.coord X) = S.coord (F X) := by
  change S.coord (F (turn R.frame (turn (star R.frame) X))) = _
  rw [turn_back]

private lemma frame_metric (p q : n → ℝ) (U : Frame n) (h : turn U (dm p) = dm q)
    (X : Matrix n n ℂ) (s : ℝ) : metric q (turn U X) s = metric p X s := by
  apply metric_conjugate p q U.val U.property.1 U.property.2 _ X s
  change U.val * dm p = dm q * U.val
  have hu : U.valᴴ * U.val = 1 := U.property.1
  rw [← h,turn_eq,Matrix.mul_assoc (U.val * dm p),hu,mul_one]

omit [DecidableEq n] in
private lemma floor_size (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hf : FloorOnStates F δ) (R : State n) :
    Fintype.card m * δ ≤ 1 := by
  have h := (hf _ R.pd.posSemidef R.normalized).trace_nonneg
  rw [trace_sub,htp,R.normalized,trace_smul,trace_one,smul_eq_mul,sub_nonneg,mul_comm] at h
  exact_mod_cast h

def push (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ)
    (hf : FloorOnStates F δ) (R : State n) : State m :=
  ⟨F R.rho, by
    have pos : ((δ:ℂ) • (1 : Matrix m m ℂ)).PosDef :=
      Matrix.PosDef.one.smul (show (0:ℂ) < δ by simpa using hδ)
    simpa only [add_sub_cancel] using
      pos.add_posSemidef (hf _ R.pd.posSemidef R.normalized),
    (htp R.rho).trans R.normalized⟩

end Petz
end

end PartFrames

section PartSharp

/-! Sharpness of the uniform bound via a binary measure-and-prepare channel. -/

noncomputable section

namespace Petz

open Matrix
open scoped Matrix ComplexOrder

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Entrywise application of the channel to all blocks preserves positivity for any
finite reference system, in the tensor ordering (reference, system). -/
def PositiveAmpliations (F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ (r : Type) [Fintype r] (A : Matrix (r × Fin 2) (r × Fin 2) ℂ), A.PosSemidef →
    (Matrix.of (fun x y : r × m =>
      (F (A.submatrix (fun k => (x.1, k)) (fun k => (y.1, k)))) x.2 y.2)).PosSemidef

namespace Binary

/-- The two conditional output probability vectors. -/
def weights (i : m) (a δ : ℝ) (l : m) : ℝ := δ + if i = l then a else 0

/-- The channel measures in the computational basis, then prepares a diagonal state. -/
def channel (i j : m) (a δ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := diagonal fun l =>
    (weights i a δ l : ℂ) * X 0 0 + (weights j a δ l : ℂ) * X 1 1
  map_add' X Y := by
    ext u v : 1
    by_cases h : u = v
    · subst v
      simp only [diagonal_apply_eq, Matrix.add_apply]
      ring
    · simp [diagonal_apply_ne _ h]
  map_smul' c X := by
    ext u v : 1
    by_cases h : u = v
    · subst v
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp [diagonal_apply_ne _ h]

omit [Fintype m] in
private lemma channel_apply (i j : m) (a δ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    channel i j a δ X = diagonal fun l =>
      (weights i a δ l : ℂ) * X 0 0 + (weights j a δ l : ℂ) * X 1 1 := rfl

omit [Fintype m] in
private lemma weights_lo (i : m) (a δ : ℝ) (ha : 0 ≤ a) (l : m) :
    δ ≤ weights i a δ l := by
  unfold weights
  split <;> linarith

private lemma weights_sum (i : m) (a δ : ℝ) (hsum : a + Fintype.card m * δ = 1) :
    ∑ l, weights i a δ l = 1 := by
  simp [weights, Finset.sum_add_distrib, add_comm a, ← hsum]

omit [Fintype m] in
private lemma channel_pos (i j : m) (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 < δ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosSemidef) :
    (channel i j a δ X).PosSemidef := by
  rw [channel_apply, posSemidef_diagonal_iff]
  intro l
  have hw (k : m) : (0 : ℂ) ≤ weights k a δ l := by
    exact_mod_cast hd.le.trans (weights_lo k a δ ha l)
  exact add_nonneg (mul_nonneg (hw i) hX.diag_nonneg) (mul_nonneg (hw j) hX.diag_nonneg)

private lemma channel_tp (i j : m) (a δ : ℝ) (hsum : a + Fintype.card m * δ = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : (channel i j a δ X).trace = X.trace := by
  rw [channel_apply, trace_diagonal, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    weights_sum i a δ hsum, weights_sum j a δ hsum]
  simp [Matrix.trace, Fin.sum_univ_two]

omit [Fintype m] in
private lemma channel_floor (i j : m) (a δ : ℝ) (ha : 0 ≤ a) :
    FloorOnStates (channel i j a δ) δ := by
  intro X hX ht
  have hs : X 0 0 + X 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
  rw [channel_apply, ← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro l
  change 0 ≤ (weights i a δ l : ℂ) * X 0 0 + (weights j a δ l : ℂ) * X 1 1 - (δ : ℂ) • (1 : ℂ)
  have h (k : m) : 0 ≤ (weights k a δ l : ℂ) - δ := by
    exact sub_nonneg.mpr (by exact_mod_cast weights_lo k a δ ha l)
  rw [smul_eq_mul, ← hs]
  convert add_nonneg (mul_nonneg (h i) (hX.diag_nonneg (i := 0)))
    (mul_nonneg (h j) (hX.diag_nonneg (i := 1))) using 1
  ring

private lemma channel_cp (i j : m) (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 < δ) :
    PositiveAmpliations (channel i j a δ) := by
  intro r _ A hA
  have hw (k : m) := dmPSD (weights k a δ) (fun l => hd.le.trans (weights_lo k a δ ha l))
  have h := ((hA.submatrix (fun x : r => (x, 0))).kronecker (hw i)).add
    ((hA.submatrix (fun x : r => (x, 1))).kronecker (hw j))
  convert! h using 1
  ext x y : 1
  simp only [Matrix.of_apply, channel_apply, Matrix.add_apply, kroneckerMap_apply,
    Matrix.submatrix_apply, dm, diagonal_apply]
  split <;> ring

def p : Fin 2 → ℝ := fun _ => 1/2

def q (i j : m) (a δ : ℝ) (l : m) : ℝ := (weights i a δ l + weights j a δ l)/2

def x : Fin 2 → ℝ := ![1, -1]

def y (i j : m) (a δ : ℝ) (l : m) : ℝ := weights i a δ l - weights j a δ l

omit [Fintype m] in
private lemma state_map (i j : m) (a δ : ℝ) :
    channel i j a δ (dm p) = dm (q i j a δ) := by
  rw [channel_apply]
  unfold dm
  congr 1
  funext l
  simp only [diagonal_apply_eq, p, q]
  push_cast
  ring

omit [Fintype m] in
private lemma tangent_map (i j : m) (a δ : ℝ) :
    channel i j a δ (dm x) = dm (y i j a δ) := by
  rw [channel_apply]
  unfold dm
  congr 1
  funext l
  simp [x, y, sub_eq_add_neg]

private lemma p_pos (k : Fin 2) : 0 < p k := by norm_num [p]

omit [Fintype m] in
private lemma q_pos (i j : m) (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 < δ) (l : m) :
    0 < q i j a δ l := by
  unfold q
  linarith [weights_lo i a δ ha l, weights_lo j a δ ha l]

private lemma q_sum (i j : m) (a δ : ℝ) (hsum : a + Fintype.card m * δ = 1) :
    ∑ l, q i j a δ l = 1 := by
  simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, weights_sum i a δ hsum,
    weights_sum j a δ hsum]
  norm_num

private lemma diagonal_metric (p x : m → ℝ) (h : ∀ l, 0 < p l) (s : ℝ) (hs : 0 ≤ s) :
    metric p (dm x) s = ∑ l, (x l)^2 / p l := by
  rw [metric_split p h (dm x) s hs, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun i => ∑ j ∈ Finset.univ.erase i, wgt (p i) (p j) s * ‖dm x i j‖ ^ 2)]
  · simp [dm, Complex.norm_real, Real.norm_eq_abs]
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  simp [dm, diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm]

private lemma input_metric (s : ℝ) (hs : 0 ≤ s) : metric p (dm x) s = 4 := by
  rw [diagonal_metric p x p_pos s hs]
  norm_num [p, x, Fin.sum_univ_two]

private lemma output_metric (i j : m) (hij : i ≠ j) (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 < δ)
    (s : ℝ) (hs : 0 ≤ s) :
    metric (q i j a δ) (channel i j a δ (dm x)) s = (a^2 / (a+2*δ)) * 4 := by
  rw [tangent_map, diagonal_metric _ _ (q_pos i j a δ ha hd) s hs]
  have each (l : m) :
      (y i j a δ l)^2 / q i j a δ l =
        (if i = l then a^2 / ((a+2*δ)/2) else 0) +
        (if j = l then a^2 / ((a+2*δ)/2) else 0) := by
    by_cases hi : i = l
    · subst l
      simp [y, q, weights, Ne.symm hij]
      ring
    by_cases hj : j = l
    · subst l
      simp [y, q, weights, hij]
      ring
    simp [y, q, weights, hi, hj]
  simp_rw [each]
  rw [Finset.sum_add_distrib]
  simp
  field_simp
  ring

end Binary

open Binary in
/-- A single binary input attains the uniform coefficient at every extreme metric.
The witness is trace-preserving and remains positive after any finite amplification. -/
private theorem binary_sharp (i j : m) (hij : i ≠ j) (a δ : ℝ) (ha : 0 ≤ a) (hd : 0 < δ)
    (hsum : a + Fintype.card m * δ = 1) :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ)
      (p : Fin 2 → ℝ) (q : m → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ A, A.PosSemidef → (F A).PosSemidef) ∧
      (∀ A, (F A).trace = A.trace) ∧ FloorOnStates F δ ∧
      (∀ k, 0 < p k) ∧ (∀ l, 0 < q l) ∧ (∑ k, p k) = 1 ∧ (∑ l, q l) = 1 ∧
      F (dm p) = dm q ∧ X.IsHermitian ∧ X.trace = 0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        metric p X s = 4 ∧ metric q (F X) s = (a^2/(a+2*δ))*4) ∧
      PositiveAmpliations F := by
  refine ⟨channel i j a δ, p, q i j a δ, dm x, channel_pos i j a δ ha hd,
    channel_tp i j a δ hsum, channel_floor i j a δ ha, p_pos, q_pos i j a δ ha hd,
    ?_, q_sum i j a δ hsum, state_map i j a δ, ?_, ?_,
    fun s hs => ⟨input_metric s hs.1, output_metric i j hij a δ ha hd s hs.1⟩,
    channel_cp i j a δ ha hd⟩
  · norm_num [Fin.sum_univ_two, p]
  · apply Matrix.IsHermitian.ext
    intro k l
    by_cases h : k = l
    · subst k
      simp [dm]
    · simp [dm, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  · rw [dmTrace]
    norm_num [Fin.sum_univ_two, x]

end Petz

end

end PartSharp

section PartGeometry

noncomputable section
namespace Petz
open Matrix
open scoped Matrix ComplexOrder

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The Petz squared tangent norm. The state is diagonalized by the spectral theorem. -/
def g (μ : Mix) (R : State n) (X : Matrix n n ℂ) : ℝ :=
  mixed μ R.eig (R.coord X)

lemma g_pos (μ : Mix) (R : State n) (X : Matrix n n ℂ) (hx : X ≠ 0) : 0 < g μ R X :=
  mixed_pos μ R.eig R.positive _ (mt (turn_zero_iff _ X).mp hx)

private lemma g_zero (μ : Mix) (R : State n) : g μ R 0 = 0 := by simp [g]

/-- One can evaluate in any eigenbasis, including in degenerate eigenspaces. -/
theorem g_frame (μ : Mix) (R : State n) (X : Matrix n n ℂ)
    (U : Frame n) (p : n → ℝ) (h : turn U (dm p) = R.rho) :
    g μ R X = mixed μ p (turn (star U) X) := by
  have comp (V W : Frame n) (A : Matrix n n ℂ) :
      turn (V * W) A = turn V (turn W A) := by
    change (V.val * W.val) * A * (V.val * W.val)ᴴ = _
    simp only [turn_eq,conjTranspose_mul,Matrix.mul_assoc]
  have ident : turn (star R.frame * U) (dm p) = dm R.eig := by
    rw [comp,h]
    exact R.diag
  unfold g mixed
  apply MeasureTheory.integral_congr_ae
  filter_upwards with s
  have e := frame_metric p R.eig (star R.frame * U) ident (turn (star U) X) s
  rw [comp,turn_back] at e
  exact e

private lemma g_diag (μ : Mix) (p : n → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (X : Matrix n n ℂ) : g μ (State.ofDiag p hp hs) X = mixed μ p X := by
  have trivialFrame (B : Matrix n n ℂ) : turn 1 B = B := by simp [turn_eq]
  rw [g_frame μ _ _ 1 p (trivialFrame (dm p)),star_one,trivialFrame]

/-- Uniform contraction, before taking any supremum. -/
theorem petz_pointwise (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hf : FloorOnStates F δ)
    (μ : Mix) (R : State n) (S : State m) (hmap : F R.rho = S.rho)
    (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0) :
    g μ S (F X) ≤ cap (Fintype.card m) δ * g μ R X := by
  apply mixed_mono μ _ _ R.positive S.positive
  intro s hs
  rw [← frames_apply F R S X]
  exact extremal_bound _ (frames_tp F htp R.frame S.frame) hδ (floor_size F htp hf R)
    (frames_floor F hf R.frame S.frame) _ _ R.positive R.sum_eq (frames_map F R S hmap)
    _ (turn_herm _ X hx) ((turn_trace _ X).trans ht) s hs.1 hs.2

/-- The zero element makes the supremum zero also when the input has no nonzero tangent. -/
def ratios (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (μ : Mix) : Set ℝ :=
  insert 0 {r | ∃ (R : State n) (S : State m) (X : Matrix n n ℂ),
    F R.rho = S.rho ∧ X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧ r = g μ S (F X) / g μ R X}

def eta (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (μ : Mix) : ℝ := sSup (ratios F μ)
def worst (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ := ⨆ μ : Mix, eta F μ

private lemma ratios_zero (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (μ : Mix) : 0 ∈ ratios F μ :=
  Set.mem_insert _ _

private lemma ratios_bound (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) (μ : Mix) :
    cap (Fintype.card m) δ ∈ upperBounds (ratios F μ) := by
  rintro r (rfl | ⟨R,S,X,hmap,hx,ht,hn,rfl⟩)
  · exact cap_nonneg hδ hd
  exact (div_le_iff₀ (g_pos μ R X hn)).mpr (petz_pointwise F htp hδ hf μ R S hmap X hx ht)

private theorem eta_bound (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) (μ : Mix) : eta F μ ≤ cap (Fintype.card m) δ :=
  csSup_le ⟨0,ratios_zero F μ⟩ (fun _ hr => ratios_bound F htp hδ hd hf μ hr)

private theorem eta_nonneg (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) (μ : Mix) : 0 ≤ eta F μ :=
  le_csSup ⟨_,ratios_bound F htp hδ hd hf μ⟩ (ratios_zero F μ)

private lemma g_le_eta (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) (μ : Mix) (R : State n) (S : State m) (hmap : F R.rho = S.rho)
    (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0) :
    g μ S (F X) ≤ eta F μ * g μ R X := by
  by_cases hz : X = 0
  · simp [hz,g_zero]
  apply (div_le_iff₀ (g_pos μ R X hz)).mp
  exact le_csSup ⟨_,ratios_bound F htp hδ hd hf μ⟩
    (show _ ∈ ratios F μ from Or.inr ⟨R,S,X,hmap,hx,ht,hz,rfl⟩)

def sld : Mix := pointMix ⟨1,by norm_num⟩
def rld : Mix := pointMix ⟨0,by norm_num⟩

private theorem worst_bound (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) : worst F ≤ cap (Fintype.card m) δ := by
  let : Nonempty Mix := ⟨sld⟩
  exact ciSup_le (eta_bound F htp hδ hd hf)

private theorem eta_le_worst (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) (μ : Mix) : eta F μ ≤ worst F :=
  le_ciSup (show BddAbove (Set.range (eta F)) from
    ⟨_,by rintro _ ⟨ν,rfl⟩; exact eta_bound F htp hδ hd hf ν⟩) μ

omit [DecidableEq n] in
private lemma metric_sld (p : n → ℝ) (X : Matrix n n ℂ) :
    metric p X 1 = ∑ i, ∑ j, 2 * ‖X i j‖^2 / (p i + p j) := by
  unfold metric
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [wgt, one_mul, div_eq_mul_inv]
  ring

omit [DecidableEq n] in
private lemma metric_rld (p : n → ℝ) (X : Matrix n n ℂ) (hx : X.IsHermitian) :
    metric p X 0 = ∑ i, ∑ j, ‖X i j‖^2 / p i := by
  have mirror : (∑ i, ∑ j, ‖X i j‖^2 / p j) = ∑ i, ∑ j, ‖X i j‖^2 / p i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hx.apply i j, norm_star]
  have step (i j : n) : wgt (p i) (p j) 0 * ‖X i j‖^2 =
      ((‖X i j‖^2 / p i) + (‖X i j‖^2 / p j))/2 := by
    simp only [wgt,zero_mul,zero_add,add_zero,div_eq_mul_inv]
    ring
  unfold metric
  simp_rw [step, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [mirror]
  ring_nf
  simp only [Finset.sum_mul]

/-- Contraction of the two endpoint forms suffices at each fixed state. -/
private lemma from_endpoints (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (R : State n) (S : State m) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ μ ∈ ({sld,rld} : Set Mix), ∀ X : Matrix n n ℂ, X.IsHermitian → X.trace = 0 →
      g μ S (F X) ≤ L * g μ R X)
    (ν : Mix) (X : Matrix n n ℂ) (hx : X.IsHermitian) (ht : X.trace = 0) :
    g ν S (F X) ≤ L * g ν R X := by
  let G := inFrames F R.frame S.frame
  have gpos : ∀ A, A.PosSemidef → (G A).PosSemidef := fun A hA =>
    turn_psd _ _ (hpos _ (turn_psd R.frame A hA))
  have herm := hermitian_of_positive_map G gpos
  have e (μ : Mix) (hm : μ ∈ ({sld,rld} : Set Mix))
      (A : Matrix n n ℂ) (hA : A.IsHermitian) (htA : A.trace = 0) :
      mixed μ S.eig (G A) ≤ L * mixed μ R.eig A := by
    have H := h μ hm (turn R.frame A) (turn_herm _ _ hA) ((turn_trace _ A).trans htA)
    unfold g State.coord at H
    rw [turn_inv] at H
    exact H
  apply mixed_mono ν _ _ R.positive S.positive
  intro s hs
  rw [← frames_apply F R S X]
  apply traceless_envelope G _ _ R.positive S.positive L hL herm _ _ _
    (turn_herm _ X hx) ((turn_trace _ X).trans ht) s hs.1 hs.2
  · intro A hA htA
    have H := e sld (by simp) A hA htA
    simp only [sld,mixed_point,metric_sld] at H
    exact H
  · intro A hA htA
    have H := e rld (by simp) A hA htA
    simp only [rld,mixed_point] at H
    rw [metric_rld _ _ (herm A hA),metric_rld _ _ hA] at H
    exact H

private theorem endpoint_identity (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ A, A.PosSemidef → (F A).PosSemidef)
    (htp : ∀ A, (F A).trace = A.trace) {δ : ℝ} (hδ : 0 < δ) (hd : Fintype.card m * δ ≤ 1)
    (hf : FloorOnStates F δ) : worst F = max (eta F sld) (eta F rld) := by
  have le := eta_le_worst F htp hδ hd hf
  refine le_antisymm ?_ (max_le (le sld) (le rld))
  let L := max (eta F sld) (eta F rld)
  have hL : 0 ≤ L := le_max_of_le_left (eta_nonneg F htp hδ hd hf sld)
  let : Nonempty Mix := ⟨sld⟩
  apply ciSup_le
  intro ν
  apply csSup_le ⟨0,ratios_zero F ν⟩
  rintro r (rfl | ⟨R,S,X,hmap,hx,ht,hn,rfl⟩)
  · exact hL
  apply (div_le_iff₀ (g_pos ν R X hn)).mpr
  apply from_endpoints F hpos R S L hL _ ν X hx ht
  intro μ hm A hA htA
  have hu : eta F μ ≤ L := by
    rcases hm with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have nz : 0 ≤ g μ R A := by
    by_cases hz : A = 0
    · simp [hz,g_zero]
    exact (g_pos μ R A hz).le
  exact (g_le_eta F htp hδ hd hf μ R S hmap A hA htA).trans
    (mul_le_mul_of_nonneg_right hu nz)

/-- The uniform input witnesses nonemptiness of the state domain. -/
def center [Nonempty n] : State n :=
  State.ofDiag (fun _ => (Fintype.card n : ℝ)⁻¹)
    (fun _ => by positivity) (by
      have ne : (Fintype.card n : ℝ) ≠ 0 := by positivity
      simp [ne])

omit [DecidableEq n] [Fintype m] in
/-- No positivity of a Choi matrix is assumed. A floor on every normalized
PSD input implies ordinary positivity by homogeneity. -/
private lemma positive_of_floor (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hf : FloorOnStates F δ) (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (F A).PosSemidef := by
  have ho : 0 ≤ (δ:ℂ) * A.trace :=
    mul_nonneg (by simpa using hδ.le) hA.trace_nonneg
  have h := (floorHomogeneous hf A hA).add (Matrix.PosSemidef.one.smul ho)
  rwa [sub_add_cancel] at h

/-- Sharp universal bound. The conclusion also asserts that every input
state has an image in the domain of the Petz norms. -/
theorem sharp_contraction [Nonempty n] (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) (δ : ℝ) (hδ : 0 < δ)
    (hf : FloorOnStates F δ) :
    (∀ R : State n, ∃ S : State m, F R.rho = S.rho) ∧
    worst F = max (eta F sld) (eta F rld) ∧
    worst F ≤ (1-(Fintype.card m : ℝ)*δ)^2 / (1-((Fintype.card m : ℝ)-2)*δ) ∧
    (1-(Fintype.card m : ℝ)*δ)^2 / (1-((Fintype.card m : ℝ)-2)*δ) < 1 := by
  have hd := floor_size F htp hf center
  rw [show 1-((Fintype.card m : ℝ)-2)*δ = 1-(Fintype.card m : ℝ)*δ+2*δ by ring]
  exact ⟨fun R => ⟨push F htp hδ hf R, rfl⟩,
    endpoint_identity F (positive_of_floor F hδ hf) htp hδ hd hf,
    worst_bound F htp hδ hd hf, cap_strict hδ hd⟩

/-- Strict contraction from faithfulness on the entire closed input state space. -/
theorem faithful_contraction [Nonempty n] (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace)
    (hfaithful : ∀ A, A.PosSemidef → A.trace = 1 → (F A).PosDef) :
    (⨆ μ : Mix, eta F μ) < 1 := by
  obtain ⟨δ,hδ,hf⟩ := floor_of_faithful F hfaithful
  obtain ⟨_,_,h₁,h₂⟩ := sharp_contraction F htp δ hδ hf
  exact h₁.trans_lt h₂

/-- One binary CPTP channel attains the same bound for all measures,
including the maximally mixed output limit. -/
theorem optimal_constant (i j : m) (hij : i ≠ j) (δ : ℝ) (hδ : 0 < δ)
    (hd : Fintype.card m * δ ≤ 1) :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ,
      PositiveAmpliations F ∧ (∀ A, A.PosSemidef → (F A).PosSemidef) ∧
      (∀ A, (F A).trace = A.trace) ∧ FloorOnStates F δ ∧
      ∀ μ : Mix, eta F μ = (1-(Fintype.card m : ℝ)*δ)^2 / (1-((Fintype.card m : ℝ)-2)*δ) := by
  let a := 1-(Fintype.card m : ℝ)*δ
  obtain ⟨F,p,q,X,pos,tp,hf,hp,hq,sp,sq,hmap,hx,ht,hmet,cp⟩ :=
    binary_sharp i j hij a δ (sub_nonneg.mpr hd) hδ (sub_add_cancel _ _)
  refine ⟨F,cp,pos,tp,hf,?_⟩
  intro μ
  let R := State.ofDiag p hp sp
  let S := State.ofDiag q hq sq
  have hIn : g μ R X = 4 := by
    rw [g_diag]
    exact mixed_const μ p X 4 (fun s hs => (hmet s hs).1)
  have hOut : g μ S (F X) = cap (Fintype.card m) δ * 4 := by
    rw [g_diag]
    exact mixed_const μ q _ _ (fun s hs => (hmet s hs).2)
  have h := g_le_eta F tp hδ hd hf μ R S hmap X hx ht
  rw [hIn,hOut] at h
  rw [show 1-((Fintype.card m : ℝ)-2)*δ = 1-(Fintype.card m : ℝ)*δ+2*δ by ring]
  exact le_antisymm (eta_bound F tp hδ hd hf μ) (by change cap _ _ ≤ eta F μ; linarith)

end Petz
end

end PartGeometry

section PublicBounds
noncomputable section
open Matrix
open scoped ComplexOrder Matrix

namespace Petz

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem bounded_contraction (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) (δ : ℝ) (hδ : 0 < δ) (hf : FloorOnStates F δ) :
    (∀ μ, BddAbove (ratios F μ)) ∧ BddAbove (Set.range (eta F)) ∧
    (∀ μ, ∀ r ∈ ratios F μ, r ≤ eta F μ ∧ eta F μ ≤ worst F) := by
  have bd : ∀ μ, max 0 (cap (Fintype.card m) δ) ∈ upperBounds (ratios F μ) := by
    intro μ
    rintro r (rfl | ⟨R,S,X,hmap,hx,ht,hn,rfl⟩)
    · exact le_max_left _ _
    exact ((div_le_iff₀ (g_pos μ R X hn)).mpr
      (petz_pointwise F htp hδ hf μ R S hmap X hx ht)).trans (le_max_right _ _)
  have be : BddAbove (Set.range (eta F)) := by
    refine ⟨max 0 (cap (Fintype.card m) δ), ?_⟩
    rintro _ ⟨μ,rfl⟩
    exact csSup_le ⟨0, Set.mem_insert _ _⟩ (fun _ hr => bd μ hr)
  exact ⟨fun μ => ⟨_,bd μ⟩, be, fun μ _ hr =>
    ⟨le_csSup ⟨_,bd μ⟩ hr, le_ciSup be μ⟩⟩

theorem dimension_bound [Nonempty n] (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace) (δ : ℝ) (hδ : 0 < δ) (hf : FloorOnStates F δ) :
    Fintype.card m * δ ≤ 1 := by
  have _ := hδ
  exact floor_size F htp hf center

theorem uniform_on_tangents [Nonempty n] (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (htp : ∀ A, (F A).trace = A.trace)
    (hfaithful : ∀ A, A.PosSemidef → A.trace = 1 → (F A).PosDef) :
    (∀ R : State n, ∃ S : State m, F R.rho = S.rho) ∧
    ∃ c : ℝ, c < 1 ∧ ∀ (μ : Mix) (R : State n) (S : State m) (X : Matrix n n ℂ),
      F R.rho = S.rho → X.IsHermitian → X.trace = 0 → g μ S (F X) ≤ c * g μ R X := by
  obtain ⟨δ,hδ,hf⟩ := floor_of_faithful F hfaithful
  obtain ⟨maps,_,_,strict⟩ := sharp_contraction F htp δ hδ hf
  refine ⟨maps,cap (Fintype.card m) δ,?_,?_⟩
  · unfold cap
    rw [show 1-(Fintype.card m : ℝ)*δ+2*δ = 1-((Fintype.card m : ℝ)-2)*δ by ring]
    exact strict
  · intro μ R S X hmap hx ht
    exact petz_pointwise F htp hδ hf μ R S hmap X hx ht


-- The coefficient 1/12 in dimension 3 is strictly larger than the tempting
-- dimension-free square (1 - 3/4)^2 = 1/16. The same witness works for every μ.
theorem dimension_three :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      PositiveAmpliations F ∧ (∀ A, (F A).trace = A.trace) ∧
      FloorOnStates F (1/4) ∧ ∀ μ : Mix, eta F μ = 1/12 ∧ 1/16 < eta F μ := by
  obtain ⟨F,cp,_,tp,fl,H⟩ := optimal_constant (0 : Fin 3) 1 (by decide) (1/4)
    (by norm_num) (by norm_num)
  refine ⟨F,cp,tp,fl,?_⟩
  intro μ
  rw [H μ]
  norm_num

-- The limiting floor δ=1/d was included in the sharpness statement.
theorem maximal_floor :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      PositiveAmpliations F ∧ (∀ A, (F A).trace = A.trace) ∧
      FloorOnStates F (1/2) ∧ ∀ μ : Mix, eta F μ = 0 := by
  obtain ⟨F,cp,_,tp,fl,H⟩ := optimal_constant (0 : Fin 2) 1 (by decide) (1/2)
    (by norm_num) (by norm_num)
  refine ⟨F,cp,tp,fl,?_⟩
  intro μ
  rw [H μ]
  norm_num

-- A map may preserve faithfulness on interior inputs and still fail strict
-- contraction. Check the identity map against the actual ratio supremum.
theorem interior_identity (μ : Mix) :
    let I : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    (∀ A, A.PosDef → (I A).PosDef) ∧ eta I μ = 1 := by
  intro I
  refine ⟨fun _ h => h, ?_⟩
  have b : (1:ℝ) ∈ upperBounds (ratios I μ) := by
    rintro r (rfl | ⟨R,S,X,e,_,_,nz,rfl⟩)
    · norm_num
    have eq : R = S := by
      cases R
      cases S
      change _ = _ at e
      simp_all only [I, LinearMap.id_apply]
    subst S
    change g μ R X / g μ R X ≤ 1
    rw [div_self (g_pos μ R X nz).ne']
  let R : State (Fin 2) :=
    ⟨dm (fun _ => 1/2), posDef_diagonal_iff.mpr (fun i => by norm_num),
       by simp [dm]⟩
  let X := dm (fun i : Fin 2 => if i = 0 then 1 else -1)
  have hx : X.IsHermitian := by
    unfold Matrix.IsHermitian X dm
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have ht : X.trace = 0 := by simp [X,dm,Fin.sum_univ_two]
  have nz : X ≠ 0 := by
    intro h
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    norm_num [X,dm] at h0
  have a : (1:ℝ) ∈ ratios I μ :=
    Or.inr ⟨R,R,X,rfl,hx,ht,nz,(div_self (g_pos μ R X nz).ne').symm⟩
  exact le_antisymm (csSup_le ⟨1,a⟩ (fun _ h => b h)) (le_csSup ⟨1,b⟩ a)


end Petz
end
end PublicBounds
