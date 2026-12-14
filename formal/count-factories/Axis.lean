import TailSeries

/-! A necessary condition in every dimension, and an unconditional converse
for one-input finite block samplers. No assumption about D-finite series. -/
noncomputable section
namespace CountAxis
open Finset Polynomial CountTail CountRecurrence CountLaw CountFactory CountResults
open scoped Classical Polynomial

variable {I W L : Type} [Fintype I] [Fintype W]

def axis (i : I) (n : ℕ) (j : I) : ℕ := if j = i then n else 0
def oneArm (i : I) (x : ℝ) (j : I) := if j = i then x else 0
def pay (l y : L) : ℝ := if y = l then 1 else 0
def support (a : (I → ℕ) → L) (i : I) (l : L) := {n | a (axis i n) = l}

theorem collapse (a : (I → ℕ) → L) (i : I) (l : L) (x : ℝ) :
    observe a (pay l) (ht (oneArm i x)) =
      (1-z x) * tail (support a i l) 0 x := by
  let p := ht (oneArm i x)
  have hz (j : I) (hj : j ≠ i) : p j = 0 := by simp [p,ht,oneArm,hj]
  have stopEq : stop p = 1-z x := by
    unfold stop
    rw [prod_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp)]
    simp [p,ht,oneArm,z]
  have powEq (n : ℕ) : mon (axis i n) p = z x ^ n := by
    unfold mon
    rw [prod_eq_single i (fun j _ hj => by simp [axis,hj]) (by simp)]
    simp [p,ht,oneArm,axis,z]
  have inj : Function.Injective (axis i) := by
    intro n m h
    simpa [axis] using congrFun h i
  let F := fun v => pay l (a v) * law p v
  have sub : Function.support F ⊆ Set.range (axis i) := by
    intro v hv
    refine ⟨v i, ?_⟩
    funext j
    by_cases hj : j = i
    · simp [axis,hj]
    have he : v j = 0 := by
      by_contra hn
      have hm : mon v p = 0 := prod_eq_zero (mem_univ j) (by rw [hz j hj,zero_pow hn])
      exact hv (by simp [F,law,hm])
    simp [axis,hj,he]
  change ∑' v, F v = _
  rw [← inj.tsum_eq sub,tail, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold F law
  rw [stopEq,powEq]
  simp only [pay,ind,support,Set.mem_ofPred,zero_add]
  ring

def faceBit (i j : I) (b : Bool) : ℝ[X] :=
  if b then (if j = i then X else 0) else 1 - (if j = i then X else 0)

def revenue (s : W → I) (d : (W → Bool × Bool) → Option L) (i : I)
    (g : L → ℝ) (c : ℝ) : ℝ[X] :=
  ∑ w, C ((d w).elim c g) * ∏ j, faceBit i (s j) (w j).1 * faceBit i (s j) (w j).2

omit [Fintype I] in
theorem revenueEval (s : W → I) (d : (W → Bool × Bool) → Option L) (i : I)
    (g : L → ℝ) (c x : ℝ) :
    (revenue s d i g c).eval x = attempt s d (oneArm i x) g c := by
  have e (j : I) (b : Bool) : (faceBit i j b).eval x = CountWords.bit (oneArm i x j) b := by
    by_cases h : j = i <;> cases b <;> simp [faceBit,CountWords.bit,oneArm,h]
  simp only [revenue,attempt,raw,eval_finsetSum,eval_mul,eval_C,eval_prod,e]

theorem axisPeriodic (a : (I → ℕ) → L) (h : BlockLaw a) (i : I) (l : L) :
    IsSemilinearSet (support a i l) := by
  obtain ⟨W,_,s,d,ρ,_,hr,ok⟩ := h
  let Q := (1-revenue s d i (fun _ => 0) 1) * (1-Z)
  let P := revenue s d i (pay l) 0
  have valid (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      ∀ j, oneArm i x j ∈ Set.Icc (0:ℝ) 1 := by
    intro j
    unfold oneArm
    split
    · exact ⟨hx.1.le,hx.2.le⟩
    · simp
  have lohi (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      0 ≤ retry s d (oneArm i x) ∧ retry s d (oneArm i x) < 1 := by
    have e := (ok _ (valid x hx)).1 1
    simp only [pow_one] at e
    exact ⟨e.1,e.2.trans_lt hr⟩
  have evalQ (x : ℝ) : Q.eval x = (1-retry s d (oneArm i x)) * (1-z x) := by
    simp only [Q,eval_mul,eval_sub,eval_one,evalZ,revenueEval,retry]
  apply rationalSupport (Q := Q) (P := P)
  · intro x hx
    obtain ⟨lo,hi⟩ := lohi x hx
    have e := ((hasSum_geometric_of_lt_one lo hi).mul_right
      (attempt s d (oneArm i x) (pay l) 0)).unique ((ok _ (valid x hx)).2 (pay l))
    rw [collapse] at e
    rw [evalQ]
    unfold P
    rw [revenueEval,mul_assoc, ← e,mul_inv_cancel_left₀ (sub_pos.mpr hi).ne']
  · have hx : (1:ℝ)/2 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    rw [evalQ]
    exact (mul_pos (sub_pos.mpr (lohi _ hx).2) (sub_pos.mpr ((rangeZ hx).2.trans_lt
      (by norm_num)))).ne'

theorem unary [Fintype L] (a : (Unit → ℕ) → L) :
    BlockLaw a ↔ ∀ l, IsSemilinearSet {x | a x = l} := by
  refine ⟨?_,fun h => (forward a h).1⟩
  intro h l
  let F : ℕ →+ (Unit → ℕ) := ⟨⟨fun n _ => n,rfl⟩,fun _ _ => rfl⟩
  have he (n : ℕ) : axis () n = F n := by funext j; simp [axis,F]
  have eq : {x | a x = l} = F '' support a () l := by
    ext v
    constructor
    · intro hv
      have ev : F (v ()) = v := by funext j; cases j; rfl
      exact ⟨v (),show a (axis () (v ())) = l by rw [he,ev]; exact hv,ev⟩
    · rintro ⟨n,hn,rfl⟩
      change a (F n) = l
      rw [← he]
      exact hn
  rw [eq]
  exact (axisPeriodic a h () l).image F

/-- A single bad axis rules out a raw block sampler, regardless of how it
postprocesses the other arms. -/
theorem squareBarrier (a : (I → ℕ) → L) (i : I) (l : L)
    (h : ∀ n : ℕ, a (axis i n) = l ↔ ∃ r : ℕ, r^2 = n) : ¬ BlockLaw a := by
  intro hb
  apply noSquares
  rw [iffRecurs]
  have eq : support a i l = Set.range (fun r : ℕ => r^2) := Set.ext h
  rw [← eq]
  exact axisPeriodic a hb i l

end CountAxis
