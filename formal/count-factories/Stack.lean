import Mathlib

/-! From a finite transition table with stack replacements to a least polynomial
solution. Emptying the stack is the observation. Branches may have zero weight.
The total of a row may be less than one, allowing a nonreturning sink. -/
noncomputable section
namespace CountStack
open Finset Filter Topology
open scoped Classical

variable {Q Γ B : Type} [Fintype B]

abbrev Rules (Q Γ B : Type) := Q → Γ → B → Q × List Γ
abbrev Chance (Q Γ B : Type) := Q → Γ → B → ℝ
abbrev Kernel (Q Γ R : Type) := Q → Γ → Q → R

def valid (p : Chance Q Γ B) :=
  (∀ q a i, 0 ≤ p q a i) ∧ (∀ q a, ∑ i, p q a i ≤ 1)

def run (r : Rules Q Γ B) (p : Chance Q Γ B) : ℕ → Q → List Γ → Q → ℝ
  | _, q, [], b => if q = b then 1 else 0
  | 0, _, _::_, _ => 0
  | n+1, q, a::w, b =>
    ∑ i, p q a i * run r p n (r q a i).1 ((r q a i).2 ++ w) b

def hit (r : Rules Q Γ B) (p : Chance Q Γ B) (q : Q) (w : List Γ) (b : Q) :=
  ⨆ n, run r p n q w b

variable (r : Rules Q Γ B) (p : Chance Q Γ B)

theorem emptyRun (n : ℕ) (q b : Q) : run r p n q [] b = if q=b then 1 else 0 := by
  cases n <;> rfl

theorem emptyHit (q b : Q) : hit r p q [] b = if q=b then 1 else 0 := by
  simp [hit,emptyRun]

theorem bounds (hp : valid p) (n : ℕ) (q : Q) (w : List Γ) (b : Q) :
    0 ≤ run r p n q w b ∧ run r p n q w b ≤ 1 := by
  induction n generalizing q w with
  | zero => cases w <;> simp [run]; split <;> simp
  | succ n ih =>
    cases w with
    | nil => rw [emptyRun]; split <;> simp
    | cons a w =>
      rw [run]
      exact ⟨sum_nonneg (fun i _ => mul_nonneg (hp.1 q a i) (ih _ _).1),
        (sum_le_sum (fun i _ => mul_le_of_le_one_right (hp.1 q a i) (ih _ _).2)).trans
          (hp.2 q a)⟩

theorem grows (hp : valid p) (q : Q) (w : List Γ) (b : Q) :
    Monotone (fun n => run r p n q w b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing q w with
  | zero =>
    cases w with
    | nil => simp [emptyRun]
    | cons a w => exact (bounds r p hp 1 q (a::w) b).1
  | succ n ih =>
    cases w with
    | nil => simp [emptyRun]
    | cons a w =>
      simp only [run]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ _) (hp.1 _ _ i)

theorem bounded (hp : valid p) (q : Q) (w : List Γ) (b : Q) :
    BddAbove (Set.range (fun n => run r p n q w b)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bounds r p hp n q w b).2

theorem nonneg (hp : valid p) (q : Q) (w : List Γ) (b : Q) :
    0 ≤ hit r p q w b :=
  (bounds r p hp 0 q w b).1.trans (le_ciSup (bounded r p hp q w b) 0)

theorem converges (hp : valid p) (q : Q) (w : List Γ) (b : Q) :
    Tendsto (fun n => run r p n q w b) atTop (𝓝 (hit r p q w b)) :=
  tendsto_atTop_ciSup (grows r p hp q w b) (bounded r p hp q w b)

theorem firstStep (hp : valid p) (q : Q) (a : Γ) (w : List Γ) (b : Q) :
    hit r p q (a::w) b =
      ∑ i, p q a i * hit r p (r q a i).1 ((r q a i).2 ++ w) b := by
  have h : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  apply tendsto_nhds_unique ((converges r p hp q (a::w) b).comp h)
  simp only [Function.comp_def, run]
  exact tendsto_finsetSum _ fun i _ => (converges r p hp _ _ _).const_mul _

variable [Fintype Q]

theorem returnLaw (hp : valid p) (q : Q) (u v : List Γ) (b : Q) :
    hit r p q (u++v) b = ∑ c, hit r p q u c * hit r p c v b := by
  have compare (n : ℕ) (x : Q) (w : List Γ) :
      run r p n x (w++v) b ≤ ∑ c, run r p n x w c * hit r p c v b ∧
      (∑ c, run r p n x w c * hit r p c v b) ≤ hit r p x (w++v) b := by
    induction n generalizing x w with
    | zero =>
      cases w with
      | nil =>
        simp [emptyRun,ite_mul]
        exact le_ciSup (bounded r p hp x v b) 0
      | cons a w => simpa [run] using nonneg r p hp x (a::(w++v)) b
    | succ n ih =>
      cases w with
      | nil =>
        simp [emptyRun,ite_mul]
        exact le_ciSup (bounded r p hp x v b) (n+1)
      | cons a w =>
        simp only [List.cons_append, run, firstStep r p hp x a (w++v) b,
          sum_mul, mul_assoc]
        rw [sum_comm (s := (univ : Finset Q))]
        simp only [← mul_sum, ← List.append_assoc]
        exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _ _).1 (hp.1 _ _ i)),
          sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _ _).2 (hp.1 _ _ i))⟩
  have h : Tendsto (fun n => ∑ c, run r p n q u c * hit r p c v b)
      atTop (𝓝 (∑ c, hit r p q u c * hit r p c v b)) :=
    tendsto_finsetSum _ (fun c _ => (converges r p hp q u c).mul_const _)
  exact le_antisymm (le_of_tendsto_of_tendsto (converges r p hp q (u++v) b) h
    (Eventually.of_forall (fun n => (compare n q u).1)))
    (le_of_tendsto h (Eventually.of_forall (fun n => (compare n q u).2)))

def word {R : Type} [CommSemiring R] (K : Kernel Q Γ R) : List Γ → Q → Q → R
  | [], q, b => if q=b then 1 else 0
  | a::w, q, b => ∑ c, K q a c * word K w c b

def ret (q : Q) (a : Γ) (b : Q) := hit r p q [a] b

def system {R : Type} [CommSemiring R] (w : Q → Γ → B → R) (K : Kernel Q Γ R) :
    Kernel Q Γ R := fun q a b => ∑ i, w q a i * word K (r q a i).2 (r q a i).1 b

theorem returnWord (hp : valid p) (u : List Γ) (q b : Q) :
    word (ret r p) u q b = hit r p q u b := by
  induction u generalizing q with
  | nil => exact (emptyHit _ _ _ _).symm
  | cons a u ih =>
    rw [word]
    simp_rw [ih]
    exact (returnLaw r p hp q [a] u b).symm

theorem wordAppend (K : Kernel Q Γ ℝ) (u v : List Γ) (q b : Q) :
    word K (u++v) q b = ∑ c, word K u q c * word K v c b := by
  induction u generalizing q with
  | nil => simp [word,ite_mul]
  | cons a u ih =>
    simp only [List.cons_append,word,ih,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

theorem least (hp : valid p) :
    IsLeast {K : Kernel Q Γ ℝ | 0 ≤ K ∧ system r p K = K} (ret r p) := by
  constructor
  · refine ⟨fun q a b => nonneg r p hp q [a] b,?_⟩
    funext q a b
    change (∑ i, p q a i * word (ret r p) (r q a i).2 (r q a i).1 b) = hit r p q [a] b
    simp_rw [returnWord r p hp]
    simpa using (firstStep r p hp q a [] b).symm
  · rintro K ⟨pos,fix⟩
    have wp (w : List Γ) (q b : Q) : 0 ≤ word K w q b := by
      induction w generalizing q with
      | nil => rw [word];split <;> simp
      | cons a w ih => exact sum_nonneg fun c _ => mul_nonneg (pos q a c) (ih c)
    have bound (n : ℕ) (w : List Γ) (q b : Q) : run r p n q w b ≤ word K w q b := by
      induction n generalizing w q with
      | zero => cases w with
        | nil => exact le_rfl
        | cons a w => exact wp (a::w) q b
      | succ n ih =>
        cases w with
        | nil => exact le_rfl
        | cons a w =>
          rw [run,word]
          have he (c) : K q a c = ∑ i, p q a i * word K (r q a i).2 (r q a i).1 c :=
            congrFun (congrFun (congrFun fix.symm q) a) c
          simp_rw [he,sum_mul,mul_assoc]
          rw [sum_comm (s := (univ : Finset Q))]
          simp_rw [← mul_sum, ← wordAppend]
          exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ _) (hp.1 _ _ i)
    intro q a b
    apply ciSup_le
    intro n
    have h := bound n [a] q b
    rw [word] at h
    simpa only [word,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] using h


/-- The return equations are polynomials jointly in the transition weights
and the candidate return probabilities. -/
abbrev Var (Q Γ B : Type) := (Q × Γ × B) ⊕ (Q × Γ × Q)

def symbolic : Kernel Q Γ (MvPolynomial (Var Q Γ B) ℝ) :=
  system r (fun q a i => MvPolynomial.X (.inl (q,a,i)))
    (fun q a b => MvPolynomial.X (.inr (q,a,b)))

def assignment (K : Kernel Q Γ ℝ) : Var Q Γ B → ℝ
  | .inl (q,a,i) => p q a i
  | .inr (q,a,b) => K q a b

theorem polynomialSystem (K : Kernel Q Γ ℝ) (q : Q) (a : Γ) (b : Q) :
    MvPolynomial.eval (assignment p K) (symbolic r q a b) = system r p K q a b := by
  let Y : Kernel Q Γ (MvPolynomial (Var Q Γ B) ℝ) :=
    fun q a b => MvPolynomial.X (.inr (q,a,b))
  have wk (w : List Γ) (x y : Q) :
      MvPolynomial.eval (assignment p K) (word Y w x y) = word K w x y := by
    induction w generalizing x with
    | nil => by_cases e : x=y <;> simp [word,e]
    | cons c w ih =>
      rw [word,word,map_sum]
      apply sum_congr rfl
      intro z _
      rw [map_mul,ih]
      simp [Y,assignment]
  unfold symbolic system
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,MvPolynomial.eval_X]
  exact congrArg (p q a i * ·) (wk _ _ _)

theorem leastPolynomial (hp : valid p) :
    IsLeast {K : Kernel Q Γ ℝ | 0 ≤ K ∧ ∀ q a b,
      MvPolynomial.eval (assignment p K) (symbolic r q a b) = K q a b} (ret r p) := by
  have eq (K : Kernel Q Γ ℝ) : (∀ q a b,
      MvPolynomial.eval (assignment p K) (symbolic r q a b) = K q a b) ↔ system r p K = K := by
    simp only [polynomialSystem,funext_iff]
  simp_rw [eq]
  exact least r p hp

end CountStack
