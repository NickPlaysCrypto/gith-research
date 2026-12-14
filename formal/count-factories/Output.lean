import Stack

/-! A labeled halting control reports immediately, even with a nonempty stack.
Compare this semantics to the probability of reaching the same control with
an empty stack after deterministic drainage. A live control with no symbol
has no move. Machines can keep a bottom marker if needed. -/
noncomputable section
namespace CountOutput
open Finset CountStack
open scoped Classical

variable {I Q Γ J : Type}

abbrev Step (Q Γ J : Type) := Q → Γ → Bool → (Q ⊕ J) × List Γ

/-- No arm means take the false branch deterministically. -/
def coin {R : Type} [Ring R] (x : I → R) (a : Option I) (b : Bool) : R :=
  if b then a.elim 0 x else 1 - a.elim 0 x

def cube (x : I → ℝ) := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

variable (r : Step Q Γ J) (arm : Q → Γ → Option I) (x : I → ℝ)

def drain : Rules (Q ⊕ J) Γ Bool
  | .inl q, a, b => r q a b
  | .inr j, _, _ => (.inr j, [])

def select : (Q ⊕ J) → Γ → Option I
  | .inl q, a => arm q a
  | .inr _, _ => none

def weights : Chance (Q ⊕ J) Γ Bool :=
  fun q a b => coin x (select arm q a) b

theorem validWeights (hx : cube x) : valid (weights (J := J) arm x) := by
  constructor
  · intro q a b
    have h : (select arm q a).elim 0 x ∈ Set.Icc (0 : ℝ) 1 := by
      cases select arm q a with
      | none => simp
      | some i => exact hx i
    cases b
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · intro q a
    simp [weights, coin]

/-- Probability of reporting j within n live transitions. -/
def cut : ℕ → (Q ⊕ J) → List Γ → J → ℝ
  | _, .inr k, _, j => if k = j then 1 else 0
  | _, .inl _, [], _ => 0
  | 0, .inl _, _::_, _ => 0
  | n+1, .inl q, a::w, j =>
    ∑ b, coin x (arm q a) b * cut n (r q a b).1 ((r q a b).2 ++ w) j

def output (q : Q ⊕ J) (w : List Γ) (j : J) := ⨆ n, cut r arm x n q w j

theorem drained (hx : cube x) (k j : J) (w : List Γ) :
    hit (drain r) (weights arm x) (.inr k) w (.inr j) = if k=j then 1 else 0 := by
  induction w with
  | nil => simp [emptyHit]
  | cons a w ih =>
    rw [firstStep _ _ (validWeights _ _ hx)]
    simpa [Fintype.sum_bool,weights,select,drain,coin] using ih

theorem compare (hx : cube x) (n : ℕ) (q : Q ⊕ J) (w : List Γ) (j : J) :
    run (drain r) (weights arm x) n q w (.inr j) ≤ cut r arm x n q w j ∧
    cut r arm x n q w j ≤ hit (drain r) (weights arm x) q w (.inr j) := by
  have hp : valid (weights (J := J) arm x) := validWeights arm x hx
  have terminal (m : ℕ) (k : J) (u : List Γ) :
      run (drain r) (weights arm x) m (.inr k) u (.inr j) ≤ cut r arm x m (.inr k) u j ∧
      cut r arm x m (.inr k) u j ≤ hit (drain r) (weights arm x) (.inr k) u (.inr j) := by
    have e : cut r arm x m (.inr k) u j = hit (drain r) (weights arm x) (.inr k) u (.inr j) := by
      rw [drained r arm x hx]
      cases m <;> rfl
    rw [e]
    exact ⟨le_ciSup (bounded (drain r) _ hp _ _ _) m,le_rfl⟩
  induction n generalizing q w with
  | zero =>
    cases q with
    | inr k => exact terminal _ _ _
    | inl q =>
      cases w with
      | nil => simp [emptyRun,cut,emptyHit]
      | cons a w => exact ⟨le_rfl, nonneg _ _ hp _ _ _⟩
  | succ n ih =>
    cases q with
    | inr k => exact terminal _ _ _
    | inl q =>
      cases w with
      | nil => simp [emptyRun,cut,emptyHit]
      | cons a w =>
        rw [run,cut,firstStep _ _ hp]
        exact ⟨sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (ih (r q a b).1 ((r q a b).2 ++ w)).1 (hp.1 (.inl q) a b),
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (ih (r q a b).1 ((r q a b).2 ++ w)).2 (hp.1 (.inl q) a b)⟩

theorem outputHit (hx : cube x) (q : Q ⊕ J) (w : List Γ) (j : J) :
    output r arm x q w j = hit (drain r) (weights arm x) q w (.inr j) := by
  have ub : BddAbove (Set.range (fun n => cut r arm x n q w j)) := by
    refine ⟨hit (drain r) (weights arm x) q w (.inr j), ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (compare r arm x hx n q w j).2
  exact le_antisymm (ciSup_le fun n => (compare r arm x hx n q w j).2)
    (ciSup_le fun n => (compare r arm x hx n q w j).1.trans (le_ciSup ub n))

open MvPolynomial
variable [Fintype Q] [Fintype J]

/-- Variables for the input coins and candidate single-symbol return kernel. -/
abbrev V (I S Γ : Type) := I ⊕ (S × Γ × S)

def point {S : Type} (K : Kernel S Γ ℝ) : V I S Γ → ℝ
  | .inl i => x i
  | .inr (q,a,b) => K q a b

def start {S : Type} [Fintype S] (w : List Γ) (q b : S) : MvPolynomial (V I S Γ) ℝ :=
  word (fun u a v => X (.inr (u,a,v))) w q b

theorem startEval {S : Type} [Fintype S] (K : Kernel S Γ ℝ) (w : List Γ) (q b : S) :
    eval (point x K) (start w q b) = word K w q b := by
  unfold start
  induction w generalizing q with
  | nil => by_cases h : q=b <;> simp [word,h]
  | cons a w ih =>
    rw [word,word,map_sum]
    apply sum_congr rfl
    intro c _
    rw [map_mul,ih]
    simp [point]

def transition (q : Q ⊕ J) (a : Γ) (b : Q ⊕ J) : MvPolynomial (V I (Q ⊕ J) Γ) ℝ :=
  ∑ i, coin (fun u => X (.inl u)) (select arm q a) i *
    start ((drain r) q a i).2 ((drain r) q a i).1 b

theorem transitionEval (K : Kernel (Q ⊕ J) Γ ℝ) (q : Q ⊕ J) (a : Γ) (b : Q ⊕ J) :
    eval (point x K) (transition r arm q a b) =
      system (drain r) (weights arm x) K q a b := by
  unfold transition system
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,startEval]
  unfold weights
  cases i <;> cases select arm q a <;> simp [coin,point]

def solution (K : Kernel (Q ⊕ J) Γ ℝ) : Prop :=
  0 ≤ K ∧ ∀ q a b, eval (point x K) (transition r arm q a b) = K q a b

/-- A first-order description when all alphabets are finite. It contains only
polynomial comparisons and quantification over candidate real return entries. -/
def graph (q : Q ⊕ J) (w : List Γ) (j : J) (y : ℝ) : Prop :=
  ∃ K, solution r arm x K ∧ (∀ H, solution r arm x H → K ≤ H) ∧
    eval (point x K) (start w q (.inr j)) = y

theorem graphIff (hx : cube x) (q : Q ⊕ J) (w : List Γ) (j : J) (y : ℝ) :
    graph r arm x q w j y ↔ y = output r arm x q w j := by
  have hp : valid (weights (J := J) arm x) := validWeights arm x hx
  let A := ret (drain r) (weights arm x)
  have h : IsLeast {K | solution r arm x K} A := by
    have e (K) : solution r arm x K ↔ 0 ≤ K ∧ system (drain r) (weights arm x) K = K := by
      simp only [solution,transitionEval,funext_iff]
    simp_rw [e]
    exact least (drain r) _ hp
  have eq : eval (point x A) (start w q (.inr j)) = output r arm x q w j := by
    rw [startEval,outputHit r arm x hx]
    exact returnWord (drain r) _ hp w q _
  constructor
  · rintro ⟨K,hK,hmin,rfl⟩
    rw [le_antisymm (hmin A h.1) (h.2 hK)]
    exact eq
  · rintro rfl
    exact ⟨A,h.1,fun H hH => h.2 hH,eq⟩

end CountOutput
