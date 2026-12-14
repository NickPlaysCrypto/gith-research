import H1Methods.Switch.Profiles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Labelled clouds on the sphere of squared radius 1796

The switch result is conditional only on the indicated positions, norms and dot
products. Separate hypotheses on all off-diagonal inner products give the Rips
filtration in three scale ranges, with simplices specified as finite sets.
-/

noncomputable section
namespace Switch.Geometry

open Switch.Profiles
open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y : ι → E} {i j a b c f : ι} {x y : E}

def sphere (X : ι → E) : Prop := ∀ i, ‖X i‖ ^ 2 = 1796

def dots (X : ι → E) (i j : ι) : ℝ := ⟪X i, X j⟫

def distances (X : ι → E) (i j : ι) : ℝ := dist (X i) (X j)

theorem dist_sq (hx : ‖x‖ ^ 2 = 1796) (hy : ‖y‖ ^ 2 = 1796) :
    dist x y ^ 2 = 3592 - 2 * ⟪x, y⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, hx, hy]
  linarith

theorem dist56 (hx : ‖x‖ ^ 2 = 1796) (hy : ‖y‖ ^ 2 = 1796) :
    dist x y = 56 ↔ ⟪x, y⟫ = 228 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 56), dist_sq hx hy]
  constructor <;> intro h <;> linarith

theorem dist58 (hx : ‖x‖ ^ 2 = 1796) (hy : ‖y‖ ^ 2 = 1796) :
    dist x y = 58 ↔ ⟪x, y⟫ = 114 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 58), dist_sq hx hy]
  constructor <;> intro h <;> linarith

theorem dist_ge58 (hx : ‖x‖ ^ 2 = 1796) (hy : ‖y‖ ^ 2 = 1796) :
    58 ≤ dist x y ↔ ⟪x, y⟫ ≤ 114 := by
  rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 58) dist_nonneg, dist_sq hx hy]
  constructor <;> intro h <;> linarith

theorem dist_le58 (hx : ‖x‖ ^ 2 = 1796) (hy : ‖y‖ ^ 2 = 1796) :
    dist x y ≤ 58 ↔ 114 ≤ ⟪x, y⟫ := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 58), dist_sq hx hy]
  constructor <;> intro h <;> linarith

section Switch
variable [DecidableEq ι]

/-- Input conditions for the two clouds. No graph hypothesis is needed to
calculate the changed distances. -/
structure SwitchDesign (X Y : ι → E) (a b c f : ι) : Prop where
  left : sphere X
  right : sphere Y
  ab : a ≠ b
  ac : a ≠ c
  af : a ≠ f
  bc : b ≠ c
  bf : b ≠ f
  cf : c ≠ f
  at_ac : ⟪X a, X c⟫ = 228 ∧ ⟪Y a, Y c⟫ = 114
  at_af : ⟪X a, X f⟫ = 114 ∧ ⟪Y a, Y f⟫ = 228
  at_bc : ⟪X b, X c⟫ = 114 ∧ ⟪Y b, Y c⟫ = 228
  at_bf : ⟪X b, X f⟫ = 228 ∧ ⟪Y b, Y f⟫ = 114
  other : ∀ i j, i ≠ j → s(i,j) ∉ rectangle a b c f → ⟪X i, X j⟫ = ⟪Y i, Y j⟫

theorem dot_rectangle (h : SwitchDesign X Y a b c f) :
    Rectangle (dots X) (dots Y) a b c f 228 114 :=
  ⟨h.ab, h.ac, h.af, h.bc, h.bf, h.cf, by norm_num, fun i j => real_inner_comm _ _,
    fun i j => real_inner_comm _ _, h.at_ac, h.at_af, h.at_bc, h.at_bf, h.other⟩

theorem distance_rectangle (h : SwitchDesign X Y a b c f) :
    Rectangle (distances X) (distances Y) a b c f 56 58 := by
  refine ⟨h.ab, h.ac, h.af, h.bc, h.bf, h.cf, by norm_num, fun _ _ => dist_comm _ _,
    fun _ _ => dist_comm _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(dist56 (h.left a) (h.left c)).mpr h.at_ac.1,
      (dist58 (h.right a) (h.right c)).mpr h.at_ac.2⟩
  · exact ⟨(dist58 (h.left a) (h.left f)).mpr h.at_af.1,
      (dist56 (h.right a) (h.right f)).mpr h.at_af.2⟩
  · exact ⟨(dist58 (h.left b) (h.left c)).mpr h.at_bc.1,
      (dist56 (h.right b) (h.right c)).mpr h.at_bc.2⟩
  · exact ⟨(dist56 (h.left b) (h.left f)).mpr h.at_bf.1,
      (dist58 (h.right b) (h.right f)).mpr h.at_bf.2⟩
  · intro i j hij hout
    unfold distances
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq (h.left i) (h.left j), dist_sq (h.right i) (h.right j), h.other i j hij hout]

variable [Fintype ι]

theorem same_profiles (h : SwitchDesign X Y a b c f) (i : ι) :
    profile (distances X) i = profile (distances Y) i :=
  rectangle_profiles (distance_rectangle h) i

theorem same_H (h : SwitchDesign X Y a b c f) (i : ι) (t : ℝ) :
    H (distances X) i t = H (distances Y) i t :=
  H_eq_of_profiles (same_profiles h) i t

theorem changed_pairs (h : SwitchDesign X Y a b c f) :
    changes (distances X) (distances Y) = rectangle a b c f :=
  rectangle_changes (distance_rectangle h)

theorem exactly_four (h : SwitchDesign X Y a b c f) :
    (changes (distances X) (distances Y)).card = 4 :=
  rectangle_card (distance_rectangle h)

theorem at_least_two (h : SwitchDesign X Y a b c f) : 2 ≤ (moved X Y).card :=
  two_moved_realizations dist dist_comm (same_profiles h) h.ac (by
    change distances X a c ≠ distances Y a c
    rw [(distance_rectangle h).at_ac.1, (distance_rectangle h).at_ac.2]
    norm_num)

theorem moved_labels (h : SwitchDesign X Y a b c f)
    (fixed : ∀ i, i ≠ c → i ≠ f → X i = Y i) : moved X Y = {c, f} :=
  rectangle_moved (distance_rectangle h)
    (fun i j hi hj => by rw [distances, distances, hi, hj]) fixed

theorem exactly_two (h : SwitchDesign X Y a b c f)
    (fixed : ∀ i, i ≠ c → i ≠ f → X i = Y i) : (moved X Y).card = 2 := by
  rw [moved_labels h fixed, Finset.card_pair h.cf]

end Switch

section Filtration

/-- Positive pairs have dot product 228 and all remaining distinct pairs
have dot product at most 114. The relation is evaluated off the diagonal. -/
structure GraphDesign (X : ι → E) (Adj : ι → ι → Prop) : Prop where
  norm : sphere X
  edge : ∀ i j, i ≠ j → Adj i j → ⟪X i, X j⟫ = 228
  nonedge : ∀ i j, i ≠ j → ¬ Adj i j → ⟪X i, X j⟫ ≤ 114

/-- Membership in the closed Rips complex, using the diameter convention. -/
def Rips (X : ι → E) (t : ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, dist (X i) (X j) ≤ t

def Clique (Adj : ι → ι → Prop) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj i j

variable {Adj : ι → ι → Prop} {t : ℝ} {S : Finset ι}

theorem edge_length (g : GraphDesign X Adj) (hij : i ≠ j) (h : Adj i j) :
    dist (X i) (X j) = 56 :=
  (dist56 (g.norm i) (g.norm j)).mpr (g.edge i j hij h)

theorem nonedge_length (g : GraphDesign X Adj) (hij : i ≠ j) (h : ¬ Adj i j) :
    58 ≤ dist (X i) (X j) :=
  (dist_ge58 (g.norm i) (g.norm j)).mpr (g.nonedge i j hij h)

theorem separation (g : GraphDesign X Adj) (hij : i ≠ j) : 56 ≤ dist (X i) (X j) := by
  by_cases h : Adj i j
  · exact (edge_length g hij h).ge
  · exact le_trans (by norm_num) (nonedge_length g hij h)

theorem injective (g : GraphDesign X Adj) : Function.Injective X := by
  intro i j he
  by_contra hij
  have h := separation g hij
  rw [he, dist_self] at h
  norm_num at h

theorem plateau_edge (g : GraphDesign X Adj) (lo : 56 ≤ t) (hi : t < 58)
    (hij : i ≠ j) : dist (X i) (X j) ≤ t ↔ Adj i j := by
  constructor
  · intro ht
    by_contra hn
    exact hi.not_ge ((nonedge_length g hij hn).trans ht)
  · intro h
    rw [edge_length g hij h]
    exact lo

theorem rips_discrete (g : GraphDesign X Adj) (lo : 0 ≤ t) (hi : t < 56) :
    Rips X t S ↔ S.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro hs i hi' j hj
    by_contra hij
    exact hi.not_ge ((separation g hij).trans (hs i hi' j hj))
  · intro hs i hi' j hj
    rwa [hs i hi' j hj, dist_self]

/-- Every simplex on the whole half-open interval is exactly a graph clique. -/
theorem rips_plateau (g : GraphDesign X Adj) (lo : 56 ≤ t) (hi : t < 58) :
    Rips X t S ↔ Clique Adj S := by
  constructor
  · exact fun hs i hsi j hsj hij => (plateau_edge g lo hi hij).mp (hs i hsi j hsj)
  · intro hs i hsi j hsj
    by_cases hij : i = j
    · rw [hij, dist_self]
      exact le_trans (by norm_num) lo
    exact (plateau_edge g lo hi hij).mpr (hs i hsi j hsj hij)

/-- A color vertex with dot product at least 114 against every other vertex
is a cone point at every scale at or above 58. -/
theorem rips_cone [DecidableEq ι] (h : sphere X) (lo : 58 ≤ t)
    (color : ∀ j, a ≠ j → 114 ≤ ⟪X a, X j⟫) (hs : Rips X t S) :
    Rips X t (insert a S) := by
  have hac (j : ι) : dist (X a) (X j) ≤ t := by
    by_cases haj : a = j
    · rw [haj, dist_self]
      exact le_trans (by norm_num) lo
    exact ((dist_le58 (h a) (h j)).mpr (color j haj)).trans lo
  intro i hi j hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hac j
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [dist_comm]
    exact hac i
  exact hs i hi j hj

end Filtration

section Construction

/-!
A common cloud Z already contains all coordinates except the two switch blocks.
For each block one can use either 114 ones or just the three entries 7,7,4.
All results below hold for any block vector of squared norm 114.
-/

variable {κ τ : Type*} [Fintype κ] [Fintype τ]
variable {Z : ι → EuclideanSpace ℝ κ} {w : EuclideanSpace ℝ τ}

/-- Concatenate coordinate arrays without imposing any identification of labels. -/
def appendBlocks (z : EuclideanSpace ℝ κ) (u v : EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ (κ ⊕ τ ⊕ τ) :=
  WithLp.toLp 2 (Sum.elim z.ofLp (Sum.elim u.ofLp v.ofLp))

theorem append_inner (z z' : EuclideanSpace ℝ κ) (u v u' v' : EuclideanSpace ℝ τ) :
    ⟪appendBlocks z u v, appendBlocks z' u' v'⟫ =
      ⟪z, z'⟫ + (⟪u, u'⟫ + ⟪v, v'⟫) := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

def onesBlock : EuclideanSpace ℝ (Fin 114) := WithLp.toLp 2 (fun _ => 1)

def shortBlock : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(7 : ℝ), 7, 4]

theorem ones_width : ‖onesBlock‖ ^ 2 = 114 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [onesBlock]

theorem short_width : ‖shortBlock‖ ^ 2 = 114 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [shortBlock, Fin.sum_univ_succ]

variable [DecidableEq ι]

/-- A copy of w at the two selected labels, zero at all other labels. -/
def block (w : EuclideanSpace ℝ τ) (a c i : ι) : EuclideanSpace ℝ τ :=
  if i = a ∨ i = c then w else 0

def augment (Z : ι → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ τ)
    (a b c f i : ι) : EuclideanSpace ℝ (κ ⊕ τ ⊕ τ) :=
  appendBlocks (Z i) (block w a c i) (block w b f i)

theorem block_inner (hw : ‖w‖ ^ 2 = 114) (a c : ι) (hij : i ≠ j) :
    ⟪block w a c i, block w a c j⟫ = if s(i,j) = s(a,c) then 114 else 0 := by
  simp only [block, Sym2.eq_iff]
  split_ifs <;> simp only [inner_zero_left, inner_zero_right, real_inner_self_eq_norm_sq, hw] <;>
    grind

theorem augment_inner (Z : ι → EuclideanSpace ℝ κ) (hw : ‖w‖ ^ 2 = 114)
    (a b c f : ι) (hij : i ≠ j) :
    ⟪augment Z w a b c f i, augment Z w a b c f j⟫ =
      ⟪Z i, Z j⟫ + ((if s(i,j) = s(a,c) then 114 else 0) +
        (if s(i,j) = s(b,f) then 114 else 0)) := by
  rw [augment, augment, append_inner, block_inner hw _ _ hij, block_inner hw _ _ hij]

omit [Fintype κ] [Fintype τ] in
theorem augment_fixed (Z : ι → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ τ)
    (a b : ι) (hic : i ≠ c) (hif : i ≠ f) :
    augment Z w a b c f i = augment Z w a b f c i := by
  simp [augment, block, hic, hif]

/-- Base cloud with private padding already in place. The four corners each
reserve 114 units of squared norm. Adj describes edges outside the rectangle. -/
structure Base (Z : ι → EuclideanSpace ℝ κ) (Adj : ι → ι → Prop) (a b c f : ι) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  af : a ≠ f
  bc : b ≠ c
  bf : b ≠ f
  cf : c ≠ f
  norm : ∀ i, ‖Z i‖ ^ 2 = if i = a ∨ i = b ∨ i = c ∨ i = f then 1682 else 1796
  cross : ∀ i j, s(i,j) ∈ rectangle a b c f → ⟪Z i, Z j⟫ = 114
  edge : ∀ i j, i ≠ j → s(i,j) ∉ rectangle a b c f → Adj i j → ⟪Z i, Z j⟫ = 228
  nonedge : ∀ i j, i ≠ j → s(i,j) ∉ rectangle a b c f → ¬ Adj i j → ⟪Z i, Z j⟫ ≤ 114

variable {Adj : ι → ι → Prop}

theorem rectangle_flip (a b c f : ι) : rectangle a b f c = rectangle a b c f := by
  ext x
  simp only [rectangle, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem Base.flip (z : Base Z Adj a b c f) : Base Z Adj a b f c := by
  refine ⟨z.ab, z.af, z.ac, z.bf, z.bc, z.cf.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [z.norm, or_comm (a := i = c) (b := i = f)]
  · rw [rectangle_flip]
    exact z.cross
  · rw [rectangle_flip]
    exact z.edge
  · rw [rectangle_flip]
    exact z.nonedge

theorem augment_sphere (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114) :
    sphere (augment Z w a b c f) := by
  intro i
  rw [← real_inner_self_eq_norm_sq, augment, append_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, z.norm]
  have ab := z.ab
  have af := z.af
  have bc := z.bc
  have cf := z.cf
  simp only [block]
  split_ifs <;> simp only [norm_zero, hw] <;> norm_num1
  all_goals grind

/-- Complete the common graph by the selected matching. -/
def matching (Adj : ι → ι → Prop) (a b c f i j : ι) : Prop :=
  s(i,j) = s(a,c) ∨ s(i,j) = s(b,f) ∨ (s(i,j) ∉ rectangle a b c f ∧ Adj i j)

theorem augment_graph (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114) :
    GraphDesign (augment Z w a b c f) (matching Adj a b c f) := by
  have hd : s(a,c) ≠ s(b,f) := by simp [z.ab, z.af]
  refine ⟨augment_sphere z hw, ?_, ?_⟩
  · intro i j hij h
    rw [augment_inner Z hw _ _ _ _ hij]
    rcases h with h | h | ⟨ho, he⟩
    · rw [z.cross i j (by simp only [rectangle, Finset.mem_insert, h, true_or])]
      rw [h, if_pos rfl, if_neg hd]
      norm_num
    · rw [z.cross i j (by rw [h]; simp [rectangle])]
      rw [h, if_neg hd.symm, if_pos rfl]
      norm_num
    · rw [z.edge i j hij ho he]
      simp only [rectangle, Finset.mem_insert, Finset.mem_singleton, not_or] at ho
      rw [if_neg ho.1, if_neg ho.2.2.2]
      norm_num
  · intro i j hij h
    rw [augment_inner Z hw _ _ _ _ hij]
    simp only [matching, not_or] at h
    rw [if_neg h.1, if_neg h.2.1, add_zero, add_zero]
    by_cases hr : s(i,j) ∈ rectangle a b c f
    · exact (z.cross i j hr).le
    exact z.nonedge i j hij hr fun he => h.2.2 ⟨hr, he⟩

theorem augment_switch (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114) :
    SwitchDesign (augment Z w a b c f) (augment Z w a b f c) a b c f := by
  have h₁ := augment_graph z hw
  have h₂ := augment_graph z.flip hw
  refine ⟨h₁.norm, h₂.norm, z.ab, z.ac, z.af, z.bc, z.bf, z.cf, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h₁.edge a c z.ac (.inl rfl), ?_⟩
    rw [augment_inner Z hw _ _ _ _ z.ac, z.cross a c (by simp [rectangle])]
    simp [z.cf, z.af, z.ab, z.ac]
  · refine ⟨?_, h₂.edge a f z.af (.inl rfl)⟩
    rw [augment_inner Z hw _ _ _ _ z.af, z.cross a f (by simp [rectangle])]
    simp [z.cf.symm, z.af, z.ab, z.ac]
  · refine ⟨?_, h₂.edge b c z.bc (.inr (.inl rfl))⟩
    rw [augment_inner Z hw _ _ _ _ z.bc, z.cross b c (by simp [rectangle])]
    simp [z.cf, z.bf, z.ab.symm, z.bc]
  · refine ⟨h₁.edge b f z.bf (.inr (.inl rfl)), ?_⟩
    rw [augment_inner Z hw _ _ _ _ z.bf, z.cross b f (by simp [rectangle])]
    simp [z.cf.symm, z.bf, z.ab.symm, z.bc]
  · intro i j hij ho
    simp only [rectangle, Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    rw [augment_inner Z hw _ _ _ _ hij, augment_inner Z hw _ _ _ _ hij,
      if_neg ho.1, if_neg ho.2.2.2, if_neg ho.2.1, if_neg ho.2.2.1]

theorem augment_cone (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114)
    {t : ℝ} (lo : 58 ≤ t) {k : ι} (color : ∀ j, k ≠ j → 114 ≤ ⟪Z k, Z j⟫)
    {S : Finset ι} (hs : Rips (augment Z w a b c f) t S) :
    Rips (augment Z w a b c f) t (insert k S) := by
  apply rips_cone (augment_sphere z hw) lo _ hs
  intro j hkj
  rw [augment_inner Z hw _ _ _ _ hkj]
  split_ifs <;> linarith [color j hkj]

/-- The entire scale analysis of one cloud, stated directly for finite sets. -/
structure Stages (X : ι → E) (Adj : ι → ι → Prop) (k : ι) : Prop where
  distinct : Function.Injective X
  discrete : ∀ t : ℝ, 0 ≤ t → t < 56 → ∀ S, Rips X t S ↔ S.card ≤ 1
  plateau : ∀ t : ℝ, 56 ≤ t → t < 58 → ∀ S, Rips X t S ↔ Clique Adj S
  cone : ∀ t : ℝ, 58 ≤ t → ∀ S, Rips X t S → Rips X t (insert k S)

theorem augment_stages (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114)
    {k : ι} (color : ∀ j, k ≠ j → 114 ≤ ⟪Z k, Z j⟫) :
    Stages (augment Z w a b c f) (matching Adj a b c f) k :=
  ⟨injective (augment_graph z hw), fun _ lo hi _ => rips_discrete (augment_graph z hw) lo hi,
    fun _ lo hi _ => rips_plateau (augment_graph z hw) lo hi,
    fun _ lo _ => augment_cone z hw lo color⟩

/-- A single statement joining the two-block construction to all finite
distance and simplex conclusions. The cone label can be any color. -/
structure Conclusions [Fintype ι] (X Y : ι → E) (Adj : ι → ι → Prop)
    (a b c f k : ι) : Prop where
  swap : Rectangle (distances X) (distances Y) a b c f 56 58
  profiles : ∀ i, profile (distances X) i = profile (distances Y) i
  distributions : ∀ i t, H (distances X) i t = H (distances Y) i t
  pairs : changes (distances X) (distances Y) = rectangle a b c f
  four : (changes (distances X) (distances Y)).card = 4
  labels : moved X Y = {c, f}
  two : (moved X Y).card = 2
  left : Stages X (matching Adj a b c f) k
  right : Stages Y (matching Adj a b f c) k

theorem two_blocks [Fintype ι] (z : Base Z Adj a b c f) (hw : ‖w‖ ^ 2 = 114)
    {k : ι} (color : ∀ j, k ≠ j → 114 ≤ ⟪Z k, Z j⟫) :
    Conclusions (augment Z w a b c f) (augment Z w a b f c) Adj a b c f k := by
  have h := augment_switch z hw
  have fixed := fun i (hic : i ≠ c) (hif : i ≠ f) => augment_fixed Z w a b hic hif
  exact ⟨distance_rectangle h, same_profiles h, same_H h, changed_pairs h, exactly_four h,
    moved_labels h fixed, exactly_two h fixed, augment_stages z hw color,
    augment_stages z.flip hw color⟩

end Construction

section Common

/-!
Pair blocks and private padding. The coordinate width of each block is its
own natural number. Thus no zero-padding of the ambient coordinate array is
needed when different edges have different initial scalar products.
-/

variable {κ γ : Type*} [Fintype κ] [Fintype γ]

abbrev Slots (w : γ → ℕ) := Σ q, Fin (w q)

open scoped Classical in
/-- Fresh coordinates for every block, one at every coordinate of an
incident block and zero elsewhere. -/
def indicators (w : γ → ℕ) (A : γ → Prop) : EuclideanSpace ℝ (Slots w) :=
  WithLp.toLp 2 (fun p : Slots w => if A p.1 then 1 else 0)

theorem indicators_inner (w : γ → ℕ) (A B : γ → Prop) [DecidablePred A] [DecidablePred B] :
    ⟪indicators w A, indicators w B⟫ = ∑ q, if A q ∧ B q then (w q : ℝ) else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro q
  by_cases ha : A q <;> by_cases hb : B q <;>
    simp [indicators, ha, hb]

variable {P : Finset (Sym2 ι)} [DecidableEq ι]

def pairBlocks (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ) (i : ι) :
    EuclideanSpace ℝ (Slots (fun q : P => W q)) :=
  indicators (fun q : P => W q) (fun q => i ∈ q.val)

theorem pair_inner (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ) (i j : ι) :
    ⟪pairBlocks P W i, pairBlocks P W j⟫ =
      ∑ q ∈ P, if i ∈ q ∧ j ∈ q then (W q : ℝ) else 0 := by
  rw [pairBlocks, pairBlocks, indicators_inner]
  simp only [← Finset.sum_attach P (fun q => if i ∈ q ∧ j ∈ q then (W q : ℝ) else 0)]
  rfl

theorem pair_off (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ) (hij : i ≠ j) :
    ⟪pairBlocks P W i, pairBlocks P W j⟫ =
      if s(i,j) ∈ P then (W s(i,j) : ℝ) else 0 := by
  rw [pair_inner]
  simp only [Sym2.mem_and_mem_iff hij, Finset.sum_ite_eq']

def spent (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ) (i : ι) : ℕ :=
  ∑ q ∈ P, if i ∈ q then W q else 0

theorem pair_diag (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ) (i : ι) :
    ⟪pairBlocks P W i, pairBlocks P W i⟫ = (spent P W i : ℝ) := by
  rw [pair_inner]
  simp [spent, Nat.cast_sum]

theorem spent_bound (P : Finset (Sym2 ι)) (W : Sym2 ι → ℕ)
    (cap : ∀ q ∈ P, W q ≤ 228) (i : ι) :
    spent P W i ≤ (P.filter (fun q => i ∈ q)).card * 228 := by
  rw [spent, ← Finset.sum_filter]
  calc
    _ ≤ ∑ _q ∈ P.filter (fun q => i ∈ q), 228 :=
      Finset.sum_le_sum (fun q h => cap q (Finset.mem_filter.mp h).1)
    _ = _ := by simp

variable [Fintype ι]

theorem private_inner (p : ι → ℕ) (i j : ι) :
    ⟪indicators p (fun k => k = i), indicators p (fun k => k = j)⟫ =
      if i = j then (p i : ℝ) else 0 := by
  rw [indicators_inner]
  simp only [ite_and]
  rw [Finset.sum_ite_eq']
  simp

/-- Concatenate the initial coordinates, pair blocks, and private padding. -/
def common (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i : ι) :
    EuclideanSpace ℝ (κ ⊕ Slots (fun q : P => W q) ⊕ Slots p) :=
  WithLp.toLp 2 (Sum.elim (U i).ofLp
    (Sum.elim (pairBlocks P W i).ofLp (indicators p (fun k => k = i)).ofLp))

omit [DecidableEq ι] in
theorem common_inner (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i j : ι) :
    ⟪common U P W p i, common U P W p j⟫ =
      ⟪U i, U j⟫ + (⟪pairBlocks P W i, pairBlocks P W j⟫ +
        ⟪indicators p (fun k => k = i), indicators p (fun k => k = j)⟫) := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

theorem common_off (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (hij : i ≠ j) :
    ⟪common U P W p i, common U P W p j⟫ =
      ⟪U i, U j⟫ + (if s(i,j) ∈ P then (W s(i,j) : ℝ) else 0) := by
  rw [common_inner, pair_off _ _ hij, private_inner, if_neg hij, add_zero]

def target (a b c f : ι) (q : Sym2 ι) : ℕ :=
  if q ∈ rectangle a b c f then 114 else 228

def width (U : ι → EuclideanSpace ℝ κ) (a b c f : ι) (q : Sym2 ι) : ℕ :=
  target a b c f q -
    ⌊Sym2.lift ⟨fun i j => ⟪U i, U j⟫, fun _ _ => real_inner_comm _ _⟩ q⌋₊

def allowance (a b c f i : ι) : ℕ :=
  if i = a ∨ i = b ∨ i = c ∨ i = f then 1682 else 1796

def padding (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι)) (a b c f i : ι) : ℕ :=
  allowance a b c f i - (⌊‖U i‖ ^ 2⌋₊ + spent P (width U a b c f) i)

/-- The common cloud is computed directly from the seed coordinates, the list
of ordinary pair blocks and the four switched labels. -/
def padded (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι)) (a b c f : ι) :=
  common U P (width U a b c f) (padding U P a b c f)

/-- Numerical and combinatorial hypotheses on the initial coordinates alone.
P lists all ordinary pairs receiving a block, including the switch rectangle.
Color incidence is encoded in the initial coordinates. -/
structure Seed (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (Adj : ι → ι → Prop) (a b c f : ι) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  af : a ≠ f
  bc : b ≠ c
  bf : b ≠ f
  cf : c ≠ f
  budget : ∀ i, ∃ n : ℕ, ‖U i‖ ^ 2 = n ∧
    ((n ≤ 108 ∧ (P.filter (fun q => i ∈ q)).card ≤ 4) ∨
     (n ≤ 1558 ∧ (P.filter (fun q => i ∈ q)).card = 0))
  cross : rectangle a b c f ⊆ P
  small : ∀ i j, i ≠ j → s(i,j) ∈ P → ∃ n : ℕ, n ≤ 108 ∧ ⟪U i, U j⟫ = n
  ordinary : ∀ i j, i ≠ j → s(i,j) ∈ P → s(i,j) ∉ rectangle a b c f → Adj i j
  edge : ∀ i j, i ≠ j → s(i,j) ∉ P → Adj i j → ⟪U i, U j⟫ = 228
  nonedge : ∀ i j, i ≠ j → s(i,j) ∉ P → ¬ Adj i j → ⟪U i, U j⟫ ≤ 114

variable {U : ι → EuclideanSpace ℝ κ} {Adj : ι → ι → Prop}

omit [Fintype ι] in
theorem width_cap (U : ι → EuclideanSpace ℝ κ) (a b c f : ι) (q : Sym2 ι) :
    width U a b c f q ≤ 228 := by
  exact le_trans (Nat.sub_le _ _) (by unfold target; split <;> decide)

theorem padded_norm (z : Seed U P Adj a b c f) (i : ι) :
    ‖padded U P a b c f i‖ ^ 2 = if i = a ∨ i = b ∨ i = c ∨ i = f then 1682 else 1796 := by
  obtain ⟨n, hn, hn'⟩ := z.budget i
  have hsp := spent_bound P (width U a b c f) (fun q _ => width_cap U a b c f q) i
  have hle : n + spent P (width U a b c f) i ≤ allowance a b c f i := by
    unfold allowance
    split <;> omega
  unfold padded
  rw [← real_inner_self_eq_norm_sq, common_inner, real_inner_self_eq_norm_sq, hn,
      pair_diag, private_inner, if_pos rfl, padding, hn, Nat.floor_natCast, Nat.cast_sub hle,
      Nat.cast_add]
  unfold allowance
  split <;> push_cast <;> ring

theorem padded_pair (z : Seed U P Adj a b c f) (hij : i ≠ j) (hp : s(i,j) ∈ P) :
    ⟪padded U P a b c f i, padded U P a b c f j⟫ = (target a b c f s(i,j) : ℝ) := by
  obtain ⟨n, hn, he⟩ := z.small i j hij hp
  have hle : n ≤ target a b c f s(i,j) := by unfold target; split <;> omega
  unfold padded
  rw [common_off _ _ _ _ hij, if_pos hp, width, Sym2.lift_mk]
  change ⟪U i, U j⟫ + ((target a b c f s(i,j) - ⌊⟪U i, U j⟫⌋₊ : ℕ) : ℝ) = _
  rw [he, Nat.floor_natCast, Nat.cast_sub hle]
  ring

theorem padded_other (U : ι → EuclideanSpace ℝ κ) (a b c f : ι)
    (hij : i ≠ j) (hp : s(i,j) ∉ P) :
    ⟪padded U P a b c f i, padded U P a b c f j⟫ = ⟪U i, U j⟫ := by
  unfold padded
  rw [common_off _ _ _ _ hij, if_neg hp, add_zero]

theorem padded_base (z : Seed U P Adj a b c f) :
    Base (padded U P a b c f) Adj a b c f := by
  refine ⟨z.ab, z.ac, z.af, z.bc, z.bf, z.cf, padded_norm z, ?_, ?_, ?_⟩
  · intro i j hr
    have hij : i ≠ j := by
      have ac := z.ac
      have af := z.af
      have bc := z.bc
      have bf := z.bf
      simp only [rectangle, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hr
      grind
    rw [padded_pair z hij (z.cross hr), target, if_pos hr]
    norm_num
  · intro i j hij hr ha
    by_cases hp : s(i,j) ∈ P
    · rw [padded_pair z hij hp, target, if_neg hr]
      norm_num
    rw [padded_other U a b c f hij hp]
    exact z.edge i j hij hp ha
  · intro i j hij hr ha
    have hp : s(i,j) ∉ P := fun hp => ha (z.ordinary i j hij hp hr)
    rw [padded_other U a b c f hij hp]
    exact z.nonedge i j hij hp ha

theorem padded_color (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (a b c f : ι) {k : ι} (hc : ∀ j, k ≠ j → 114 ≤ ⟪U k, U j⟫) :
    ∀ j, k ≠ j → 114 ≤ ⟪padded U P a b c f k, padded U P a b c f j⟫ := by
  intro j hkj
  unfold padded
  rw [common_off _ _ _ _ hkj]
  exact (hc j hkj).trans (le_add_of_nonneg_right (by split <;> positivity))

/-- Complete pair blocks and private padding, then switch the two last blocks. -/
theorem construct {τ : Type*} [Fintype τ] (z : Seed U P Adj a b c f)
    {w : EuclideanSpace ℝ τ} (hw : ‖w‖ ^ 2 = 114)
    {k : ι} (color : ∀ j, k ≠ j → 114 ≤ ⟪U k, U j⟫) :
    Conclusions (augment (padded U P a b c f) w a b c f)
      (augment (padded U P a b c f) w a b f c) Adj a b c f k :=
  two_blocks (padded_base z) hw (padded_color U P a b c f color)

/-- Natural-valued entries, viewed as real coordinates. -/
def Integral (v : EuclideanSpace ℝ κ) : Prop := ∀ i, ∃ n : ℕ, v i = n

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem common_integral (U : ι → EuclideanSpace ℝ κ) (P : Finset (Sym2 ι))
    (W : Sym2 ι → ℕ) (p : ι → ℕ) (i : ι) (h : Integral (U i)) :
    Integral (common U P W p i) := by
  rintro (q | q | q)
  · exact h q
  · simp only [common, pairBlocks, indicators, PiLp.toLp_apply, Sum.elim_inr, Sum.elim_inl]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · simp only [common, indicators, PiLp.toLp_apply, Sum.elim_inr]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

omit [Fintype κ] [Fintype ι] in
theorem augment_integral {τ : Type*} {w : EuclideanSpace ℝ τ} (hw : Integral w)
    (Z : ι → EuclideanSpace ℝ κ) (a b c f i : ι) (h : Integral (Z i)) :
    Integral (augment Z w a b c f i) := by
  have hb (x y : ι) : Integral (block w x y i) := by
    unfold block
    split
    · exact hw
    intro q
    exact ⟨0, by simp⟩
  rintro (q | q | q)
  · exact h q
  · exact hb a c q
  · exact hb b f q

theorem ones_integral : Integral onesBlock :=
  fun _ => ⟨1, by simp [onesBlock]⟩

theorem short_integral : Integral shortBlock := by
  intro i
  refine ⟨![7, 7, 4] i, ?_⟩
  fin_cases i <;> norm_num [shortBlock]

end Common

section Colors

/-!
The only remaining data are a finite ordinary vertex set, three colors, a
demand table, and the unordered ordinary pairs that require a block. These
include all four rectangle pairs. The block degree bound is at most four.
-/

abbrev Label (ι : Type*) := Fin 3 ⊕ ι
abbrev Demands (ι : Type*) := ι → Fin 3 → Bool

variable {τ : Type*} [Fintype τ] {w : EuclideanSpace ℝ τ}

def prepend3 (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ (Fin 3 ⊕ τ) :=
  WithLp.toLp 2 (Sum.elim v.ofLp w.ofLp)

theorem prepend3_inner (v v' : EuclideanSpace ℝ (Fin 3)) (w w' : EuclideanSpace ℝ τ) :
    ⟪prepend3 v w, prepend3 v' w'⟫ = ⟪v, v'⟫ + ⟪w, w'⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

def digit (D : Demands ι) (i : ι) (k : Fin 3) : ℕ := if D i k then 6 else 3

def ordinary (D : Demands ι) (i : ι) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k => (digit D i k : ℝ))

def colorVector (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun l => if l = k then 38 else 0)

def initial (D : Demands ι) (w : EuclideanSpace ℝ τ) :
    Label ι → EuclideanSpace ℝ (Fin 3 ⊕ τ)
  | .inl k => prepend3 (colorVector k) w
  | .inr i => prepend3 (ordinary D i) 0

theorem ordinary_small (D : Demands ι) (w : EuclideanSpace ℝ τ) (i j : ι) :
    ∃ n : ℕ, n ≤ 108 ∧ ⟪initial D w (.inr i), initial D w (.inr j)⟫ = n := by
  refine ⟨∑ k, digit D i k * digit D j k, ?_, ?_⟩
  · calc
      _ ≤ ∑ _k : Fin 3, 36 := by
        apply Finset.sum_le_sum
        intro k _
        unfold digit
        split_ifs <;> decide
      _ = 108 := by simp
  · rw [initial, initial, prepend3_inner, inner_zero_left, add_zero]
    simp only [PiLp.inner_apply, Real.inner_apply, ordinary, Nat.cast_sum,
      Nat.cast_mul]

theorem color_eval (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪colorVector k, v⟫ = 38 * v k := by
  simp [PiLp.inner_apply, colorVector, mul_comm]

theorem color_dot (D : Demands ι) (hw : ‖w‖ ^ 2 = 114) (k l : Fin 3) :
    ⟪initial D w (.inl k), initial D w (.inl l)⟫ = if k = l then 1558 else 114 := by
  rw [initial, initial, prepend3_inner, color_eval, real_inner_self_eq_norm_sq, hw]
  simp only [colorVector, PiLp.toLp_apply]
  split <;> norm_num

theorem color_ordinary (D : Demands ι) (w : EuclideanSpace ℝ τ) (k : Fin 3) (i : ι) :
    ⟪initial D w (.inl k), initial D w (.inr i)⟫ = if D i k then 228 else 114 := by
  rw [initial, initial, prepend3_inner, color_eval, inner_zero_right, add_zero]
  simp only [ordinary, PiLp.toLp_apply, digit]
  split <;> norm_num

theorem initial_color (D : Demands ι) (hw : ‖w‖ ^ 2 = 114) (k : Fin 3) :
    ∀ j, Sum.inl k ≠ j → 114 ≤ ⟪initial D w (.inl k), initial D w j⟫ := by
  rintro (l | i) _
  · rw [color_dot D hw]
    split <;> norm_num
  · rw [color_ordinary]
    split <;> norm_num

omit [Fintype τ] in
theorem initial_integral (D : Demands ι) (hw : Integral w) (i : Label ι) :
    Integral (initial D w i) := by
  rcases i with k | i
  · rintro (j | j)
    · refine ⟨if j = k then 38 else 0, ?_⟩
      simp [initial, prepend3, colorVector]
    exact hw j
  · rintro (j | j)
    · exact ⟨digit D i j, rfl⟩
    exact ⟨0, by simp [initial, prepend3]⟩

variable [DecidableEq ι]

def commonGraph (D : Demands ι) (P : Finset (Sym2 (Label ι))) : Label ι → Label ι → Prop
  | .inl _, .inl _ => False
  | .inl k, .inr i => D i k
  | .inr i, .inl k => D i k
  | .inr i, .inr j => s(Sum.inr i, Sum.inr j) ∈ P

/-- No geometric data are required in this input. -/
structure GraphInput (P : Finset (Sym2 (Label ι))) (a b c f : ι) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  af : a ≠ f
  bc : b ≠ c
  bf : b ≠ f
  cf : c ≠ f
  cross : rectangle (.inr a) (.inr b) (.inr c) (.inr f) ⊆ P
  noColor : ∀ q ∈ P, ∀ k : Fin 3, Sum.inl k ∉ q
  degree : ∀ i : ι, (P.filter (fun q => Sum.inr i ∈ q)).card ≤ 4

variable {P : Finset (Sym2 (Label ι))}

theorem graph_seed (D : Demands ι) (hw : ‖w‖ ^ 2 = 114) (g : GraphInput P a b c f) :
    Seed (initial D w) P (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) := by
  refine ⟨by simpa using g.ab, by simpa using g.ac, by simpa using g.af,
    by simpa using g.bc, by simpa using g.bf, by simpa using g.cf,
    ?_, g.cross, ?_, ?_, ?_, ?_⟩
  · rintro (k | i)
    · refine ⟨1558, ?_, .inr ⟨le_rfl, ?_⟩⟩
      · rw [← real_inner_self_eq_norm_sq, color_dot D hw, if_pos rfl]
        norm_num
      · apply Finset.card_eq_zero.mpr
        exact Finset.filter_eq_empty_iff.mpr fun q hq => g.noColor q hq k
    · obtain ⟨n, hn, hdot⟩ := ordinary_small D w i i
      exact ⟨n, by rw [← real_inner_self_eq_norm_sq, hdot], .inl ⟨hn, g.degree i⟩⟩
  · rintro (k | i) j _ hp
    · exact False.elim (g.noColor _ hp k (Sym2.mem_mk_left _ _))
    rcases j with l | j
    · exact False.elim (g.noColor _ hp l (Sym2.mem_mk_right _ _))
    exact ordinary_small D w i j
  · rintro (k | i) j _ hp _
    · exact False.elim (g.noColor _ hp k (Sym2.mem_mk_left _ _))
    rcases j with l | j
    · exact False.elim (g.noColor _ hp l (Sym2.mem_mk_right _ _))
    exact hp
  · rintro (k | i) (l | j) _ hp ha
    · exact False.elim ha
    · unfold commonGraph at ha
      rw [color_ordinary, if_pos ha]
    · unfold commonGraph at ha
      rw [real_inner_comm, color_ordinary, if_pos ha]
    · exact False.elim (hp ha)
  · rintro (k | i) (l | j) hij _ ha
    · rw [color_dot D hw, if_neg (show k ≠ l from fun h => hij (congrArg Sum.inl h))]
    · unfold commonGraph at ha
      rw [color_ordinary, if_neg ha]
    · unfold commonGraph at ha
      rw [real_inner_comm, color_ordinary, if_neg ha]
    obtain ⟨n, hn, he⟩ := ordinary_small D w i j
    rw [he]
    exact_mod_cast (show n ≤ 114 by omega)

variable [Fintype ι]

/-- Explicit finite Euclidean cloud for one orientation of the two blocks.
Reversing the right endpoints uses the very same padded array. -/
def cloud (D : Demands ι) (w : EuclideanSpace ℝ τ) (P : Finset (Sym2 (Label ι)))
    (a b c f r s : ι) :=
  augment (padded (initial D w) P (.inr a) (.inr b) (.inr c) (.inr f))
    w (.inr a) (.inr b) (.inr r) (.inr s)

omit [Fintype ι] in
theorem cloud_integral (D : Demands ι) (hw : Integral w) (P : Finset (Sym2 (Label ι)))
    (a b c f r s : ι) (i : Label ι) : Integral (cloud D w P a b c f r s i) := by
  unfold cloud padded
  apply augment_integral hw
  apply common_integral
  exact initial_integral D hw i

/-- Main finite geometry theorem. It needs no input vectors, norm calculations,
or promised distances. GraphInput and the arbitrary demand array are sufficient.
Use ones_width for the full blocks or short_width for three coordinates each. -/
theorem graph_clouds (D : Demands ι) (hw : ‖w‖ ^ 2 = 114)
    (g : GraphInput P a b c f) (k : Fin 3) :
    Conclusions (cloud D w P a b c f c f) (cloud D w P a b c f f c)
      (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) :=
  construct (graph_seed D hw g) hw (initial_color D hw k)

theorem integer_clouds (D : Demands ι) (g : GraphInput P a b c f) :
    let X := cloud D onesBlock P a b c f c f
    let Y := cloud D onesBlock P a b c f f c
    (∀ i, Integral (X i)) ∧ (∀ i, Integral (Y i)) ∧
    ∀ k : Fin 3, Conclusions X Y (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) :=
  ⟨cloud_integral D ones_integral P a b c f c f,
    cloud_integral D ones_integral P a b c f f c, graph_clouds D ones_width g⟩

theorem compressed_clouds (D : Demands ι) (g : GraphInput P a b c f) :
    let X := cloud D shortBlock P a b c f c f
    let Y := cloud D shortBlock P a b c f f c
    (∀ i, Integral (X i)) ∧ (∀ i, Integral (Y i)) ∧
    ∀ k : Fin 3, Conclusions X Y (commonGraph D P) (.inr a) (.inr b) (.inr c) (.inr f) (.inl k) :=
  ⟨cloud_integral D short_integral P a b c f c f,
    cloud_integral D short_integral P a b c f f c, graph_clouds D short_width g⟩

end Colors

end Switch.Geometry
end
