import Semilinear

/-! User-facing statements for semilinear and Presburger labelings, joint
observables, additive aggregation and arrays of affine thresholds. -/
noncomputable section
namespace CountResults
open CountLaw CountCaps CountFactory CountFast CountSemilinear CountTiles
open scoped Classical

variable {I J L : Type} [Fintype I] [Fintype L]

def BlockLaw (a : (I → ℕ) → L) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (s : A → I) (d : (A → Bool × Bool) → Option L)
      (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n : ℕ, 0 ≤ retry s d x ^ n ∧ retry s d x ^ n ≤ ρ ^ n) ∧
      ∀ g : L → ℝ, HasSum (fun n : ℕ => retry s d x ^ n * attempt s d x g 0)
        (observe a g (ht x))

def FastLaw (a : (I → ℕ) → L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (A : Type) (_ : Fintype A) (s : A → I)
      (d : (I → Fin (N+1)) → (A → Bool × Bool) → Option L)
      (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : I → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ c n, 0 ≤ retry s (d c) x ^ (n : ℕ) ∧ retry s (d c) x ^ n ≤ ρ ^ n) ∧
      (∀ g : L → ℝ, HasSum (fun n : ℕ => ∑ c, output s d a x g c n)
        (observe a g (ht x))) ∧
      flips s d x ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) + ε

theorem fromEncoding (a : (I → ℕ) → L) (h : Encoded a) : BlockLaw a ∧ FastLaw a := by
  obtain ⟨H,_,u,T,j,hn,hb,hj⟩ := h
  exact ⟨synthesize u T hn hb a j hj, exactMean u T hn hb a j hj⟩

/-- The constructive direction for arbitrary semilinear fibers. No disjoint
decomposition, schedule, Bernstein coefficients or probability identities as inputs. -/
theorem forward (a : (I → ℕ) → L) (ha : ∀ l, IsSemilinearSet {x | a x = l}) :
    BlockLaw a ∧ FastLaw a :=
  fromEncoding a (semilinear a ha)

theorem presburger (a : (I → ℕ) → L) (P : Set ℕ)
    (h : ∀ l, P.Definable FirstOrder.Language.presburger {x | a x = l}) :
    BlockLaw a ∧ FastLaw a :=
  forward a fun l => FirstOrder.Language.presburger.definable_iff_isSemilinearSet.mp (h l)

/-- Coordinates may share counts. Each count is sampled once in the target law. -/
theorem joint [Fintype J] (b : J → (I → ℕ) → L)
    (h : ∀ j l, IsSemilinearSet {x | b j x = l}) :
    BlockLaw (fun x j => b j x) ∧ FastLaw (fun x j => b j x) := by
  apply forward
  intro y
  have eq : {x | (fun j => b j x) = y} = ⋂ j, {x | b j x = y j} := by
    ext x
    simp [funext_iff]
  rw [eq]
  exact IsSemilinearSet.iInter (fun j => h j (y j))

theorem aggregated (M : (I → ℕ) →+ (J → ℕ)) (a : (J → ℕ) → L)
    (h : ∀ l, IsSemilinearSet {y | a y = l}) :
    BlockLaw (a ∘ M) ∧ FastLaw (a ∘ M) :=
  forward _ fun l => (h l).preimage M

def threshold (w : I → ℤ) (b : ℤ) (v : I → ℕ) : ℤ := b + ∑ i, w i * v i

theorem affine (w : I → ℤ) (b : ℤ) : CountCharts.Affine (threshold w b) := by
  intro x y z t h
  unfold threshold
  rw [add_add_add_comm, add_add_add_comm b _ b, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : x i + t i = y i + z i := congrFun h i
  rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, he]

def alarms (w : J → I → ℤ) (b : J → ℤ) (v : I → ℕ) (j : J) :=
  decide (0 ≤ threshold (w j) (b j) v)

theorem alarmArray [Fintype J] (w : J → I → ℤ) (b : J → ℤ) :
    BlockLaw (alarms w b) ∧ FastLaw (alarms w b) := by
  apply fromEncoding
  apply encode
  intro y
  apply CountCharts.tiled
  suffices h : CountCharts.tests {x | ∀ j, alarms w b x j = y j} by
    simpa only [funext_iff] using h.1
  apply CountCharts.allOn
  intro j
  have eq : {x | ∃ n : ℕ, threshold (w j) (b j) x = ((1:ℕ):ℤ)*n} =
      {x | alarms w b x j = true} := by
    ext x
    simp only [alarms, Set.mem_ofPred, Nat.cast_one, one_mul, decide_eq_true_eq]
    constructor
    · rintro ⟨n,hn⟩; rw [hn]; omega
    · intro h
      exact ⟨_,(Int.toNat_of_nonneg h).symm⟩
  have t := CountCharts.progression _ (affine (w j) (b j)) 1 (by decide)
  rw [eq] at t
  cases y j
  · simpa [Set.compl_ofPred] using CountCharts.neg t
  · exact t

end CountResults
