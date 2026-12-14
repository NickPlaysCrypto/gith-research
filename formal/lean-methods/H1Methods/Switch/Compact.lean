import H1Methods.Switch.Geometry
import Mathlib.NumberTheory.SumFourSquares

noncomputable section
namespace Switch.Geometry

open scoped RealInnerProductSpace
variable {ι : Type*} {a b c f : ι}

section Packing

/-!
Lagrange's four-square theorem gives an alternative integer cloud. Each pair
block and each private block takes exactly four coordinates, independently of
its width. This preserves the entire Gram matrix of the padded cloud.
-/

theorem four_square_vector (n : ℕ) :
    ∃ v : EuclideanSpace ℝ (Fin 4), Integral v ∧ ‖v‖ ^ 2 = n := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  refine ⟨WithLp.toLp 2 (fun i : Fin 4 => (![a,b,c,d] i : ℝ)), ?_, ?_⟩
  · intro i
    exact ⟨![a,b,c,d] i, rfl⟩
  · rw [EuclideanSpace.real_norm_sq_eq, ← h]
    simp [Fin.sum_univ_succ]
    ring

def fourVector (n : ℕ) := Classical.choose (four_square_vector n)

theorem four_spec (n : ℕ) : Integral (fourVector n) ∧ ‖fourVector n‖ ^ 2 = n :=
  Classical.choose_spec (four_square_vector n)

variable {γ κ : Type*} [Fintype γ] [Fintype κ]

open scoped Classical in
def packed (w : γ → ℕ) (A : γ → Prop) : EuclideanSpace ℝ (γ × Fin 4) :=
  WithLp.toLp 2 (fun p : γ × Fin 4 => if A p.1 then fourVector (w p.1) p.2 else 0)

omit [Fintype γ] in
theorem packed_integral (w : γ → ℕ) (A : γ → Prop) : Integral (packed w A) := by
  rintro ⟨q, i⟩
  by_cases h : A q
  · simpa [packed, h] using (four_spec (w q)).1 i
  · exact ⟨0, by simp [packed, h]⟩

theorem packed_inner (w : γ → ℕ) (A B : γ → Prop) :
    ⟪packed w A, packed w B⟫ = ⟪indicators w A, indicators w B⟫ := by
  classical
  rw [indicators_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro q
  by_cases ha : A q <;> by_cases hb : B q
  · simp only [packed, PiLp.toLp_apply, if_pos ha, if_pos hb, if_pos (And.intro ha hb)]
    rw [← PiLp.inner_apply, real_inner_self_eq_norm_sq, (four_spec (w q)).2]
  all_goals simp [packed, ha, hb]

variable [Fintype ι]

def repack (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i : ι) :
    EuclideanSpace ℝ (κ ⊕ (P × Fin 4) ⊕ (ι × Fin 4)) :=
  WithLp.toLp 2 (Sum.elim (U i).ofLp
    (Sum.elim (packed (fun q : P => W q) (fun q => i ∈ q.val)).ofLp
      (packed p (fun k => k = i)).ofLp))

omit [Fintype ι] [Fintype κ] in
theorem repack_integral (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i : ι) (h : Integral (U i)) :
    Integral (repack U P W p i) := by
  rintro (q | q | q)
  · exact h q
  · exact packed_integral (fun x : P => W x) (fun x => i ∈ x.val) q
  · exact packed_integral p (fun k => k = i) q

theorem repack_inner (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i j : ι) :
    ⟪repack U P W p i, repack U P W p j⟫ = ⟪common U P W p i, common U P W p j⟫ := by
  rw [common_inner, pairBlocks, pairBlocks, ← packed_inner, ← packed_inner]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

variable [DecidableEq ι] {P : Finset (Sym2 ι)}
variable {U : ι → EuclideanSpace ℝ κ} {Adj : ι → ι → Prop}

def compactBase (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι)) (a b c f : ι) :=
  repack U P (width U a b c f) (padding U P a b c f)

theorem compact_base (z : Seed U P Adj a b c f) :
    Base (compactBase U P a b c f) Adj a b c f := by
  have g := padded_base z
  refine ⟨z.ab, z.ac, z.af, z.bc, z.bf, z.cf, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← real_inner_self_eq_norm_sq, compactBase, repack_inner, real_inner_self_eq_norm_sq]
    exact g.norm i
  · intro i j hr
    rw [compactBase, repack_inner]
    exact g.cross i j hr
  · intro i j hij hr he
    rw [compactBase, repack_inner]
    exact g.edge i j hij hr he
  · intro i j hij hr he
    rw [compactBase, repack_inner]
    exact g.nonedge i j hij hr he

end Packing

section IntegerClouds

variable [Fintype ι] [DecidableEq ι] {P : Finset (Sym2 (Label ι))}

/-- The first six coordinates encode the three colors and their common block.
Next are four per listed pair and four per label, followed by two blocks of three. -/
abbrev Layout (P : Finset (Sym2 (Label ι))) :=
  ((Fin 3 ⊕ Fin 3) ⊕ (P × Fin 4) ⊕ (Label ι × Fin 4)) ⊕ Fin 3 ⊕ Fin 3

omit [DecidableEq ι] in
theorem layout_card (P : Finset (Sym2 (Label ι))) :
    Fintype.card (Layout P) = 24 + 4 * Fintype.card ι + 4 * P.card := by
  simp [Layout, Fintype.card_prod, Fintype.card_sum, Label]
  omega

def compactCloud (D : Demands ι) (P : Finset (Sym2 (Label ι))) (a b c f r s : ι) :
    Label ι → EuclideanSpace ℝ (Layout P) :=
  augment (compactBase (initial D shortBlock) P (.inr a) (.inr b) (.inr c) (.inr f))
    shortBlock (.inr a) (.inr b) (.inr r) (.inr s)

omit [Fintype ι] in
theorem compact_integral (D : Demands ι) (P : Finset (Sym2 (Label ι)))
    (a b c f r s : ι) (i : Label ι) : Integral (compactCloud D P a b c f r s i) := by
  unfold compactCloud compactBase
  apply augment_integral short_integral
  apply repack_integral
  exact initial_integral D short_integral i

theorem compact_conclusions (D : Demands ι) (g : GraphInput P a b c f) (k : Fin 3) :
    Conclusions (compactCloud D P a b c f c f) (compactCloud D P a b c f f c)
      (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) := by
  apply two_blocks (compact_base (graph_seed D short_width g)) short_width
  intro j hkj
  rw [compactBase, repack_inner]
  exact padded_color _ P (.inr a) (.inr b) (.inr c) (.inr f)
    (initial_color D short_width k) j hkj

theorem packed_clouds (D : Demands ι) (g : GraphInput P a b c f) :
    let X := compactCloud D P a b c f c f
    let Y := compactCloud D P a b c f f c
    Fintype.card (Layout P) = 24 + 4 * Fintype.card ι + 4 * P.card ∧
    (∀ i, Integral (X i)) ∧ (∀ i, Integral (Y i)) ∧
    ∀ k : Fin 3, Conclusions X Y (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) :=
  ⟨layout_card P, compact_integral D P a b c f c f,
    compact_integral D P a b c f f c, compact_conclusions D g⟩

theorem two_endpoints (g : GraphInput P a b c f) (q : Sym2 (Label ι))
    (hq : q ∈ P) (simple : ¬ q.IsDiag) :
    ∑ i : ι, (if Sum.inr i ∈ q then 1 else 0 : ℕ) = 2 := by
  induction q using Sym2.ind with
  | _ x y =>
    rcases x with k | i
    · exact False.elim (g.noColor _ hq k (Sym2.mem_mk_left _ _))
    rcases y with l | j
    · exact False.elim (g.noColor _ hq l (Sym2.mem_mk_right _ _))
    have hij : i ≠ j := fun h => simple (Sym2.mk_isDiag_iff.mpr (congrArg Sum.inr h))
    rw [← Finset.card_filter]
    have heq : (Finset.univ.filter (fun k : ι => Sum.inr k ∈
        (s(Sum.inr i, Sum.inr j) : Sym2 (Label ι)))) = {i,j} := by
      ext k
      simp [Sym2.mem_iff]
    rw [heq, Finset.card_pair hij]

theorem pair_count (g : GraphInput P a b c f) (simple : ∀ q ∈ P, ¬ q.IsDiag) :
    P.card ≤ 2 * Fintype.card ι := by
  have h : P.card * 2 ≤ Fintype.card ι * 4 := by
    calc
      _ = ∑ _q ∈ P, (2 : ℕ) := by simp
      _ = ∑ q ∈ P, ∑ i : ι, (if Sum.inr i ∈ q then 1 else 0 : ℕ) :=
        Finset.sum_congr rfl fun q hq => (two_endpoints g q hq (simple q hq)).symm
      _ = ∑ i : ι, (P.filter (fun q => Sum.inr i ∈ q)).card := by
        rw [Finset.sum_comm]
        simp only [Finset.card_filter]
      _ ≤ ∑ _i : ι, (4 : ℕ) := Finset.sum_le_sum (fun i _ => g.degree i)
      _ = _ := by simp
  omega

theorem dimension_bound (g : GraphInput P a b c f) (simple : ∀ q ∈ P, ¬ q.IsDiag) :
    Fintype.card (Layout P) ≤ 12 * Fintype.card ι + 24 := by
  rw [layout_card]
  have := pair_count g simple
  omega

/-- For a loop-free list of pairs and n ordinary labels, 12n + 24 Euclidean
coordinates suffice for the two integral realizations and all scale conclusions. -/
theorem linear_dimension_clouds (D : Demands ι) (g : GraphInput P a b c f)
    (simple : ∀ q ∈ P, ¬ q.IsDiag) :
    let X := compactCloud D P a b c f c f
    let Y := compactCloud D P a b c f f c
    Fintype.card (Layout P) ≤ 12 * Fintype.card ι + 24 ∧
    (∀ i, Integral (X i)) ∧ (∀ i, Integral (Y i)) ∧
    ∀ k : Fin 3, Conclusions X Y (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) :=
  ⟨dimension_bound g simple, (packed_clouds D g).2⟩

end IntegerClouds

end Switch.Geometry
end
