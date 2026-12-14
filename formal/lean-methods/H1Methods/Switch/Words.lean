import H1Methods.Switch.Local
import Mathlib.GroupTheory.PresentedGroup

/-!
# Ordered cycle elimination

We work with assignments in an arbitrary (possibly noncommutative) test group.
Each slot stores its outgoing AB edge and its CA edge, in traversal order.
Only b,d are shared among different slots labelled by the same row.  We
describe all solutions of all face equations together, with explicit inverses.
-/

namespace Switch.Words

variable {R V W X : Type*} {G : Type} [Group G]

/-- Ordered evaluation, retaining repeated occurrences. -/
def eval (q : R → G) (w : List R) : G := (w.map q).prod

@[simp] theorem eval_nil (q : R → G) : eval q [] = 1 := rfl

@[simp] theorem eval_cons (q : R → G) (i : R) (w : List R) :
    eval q (i :: w) = q i * eval q w := rfl

theorem eval_append (q : R → G) (u v : List R) :
    eval q (u ++ v) = eval q u * eval q v := by simp [eval]

/-- The face equations of an open segment, with given incoming and final AB
edges. The two lists must have exactly the same length. -/
def Faces (b d : R → G) : G → List R → List (G × G) → G → Prop
  | a, [], [], z => z = a
  | a, i :: w, (out, c) :: tr, z =>
    out * b i * c = 1 ∧ a * d i * c = 1 ∧ Faces b d out w tr z
  | _, _, _, _ => False

def letters (b d : R → G) : R → G := fun i => d i * (b i)⁻¹

def recover (b q : R → G) : R → G := fun i => q i * b i

@[simp] theorem letters_recover (b q : R → G) : letters b (recover b q) = q := by
  funext i
  simp [letters, recover]

@[simp] theorem recover_letters (b d : R → G) : recover b (letters b d) = d := by
  funext i
  simp [letters, recover]

/-- Reconstruct every outgoing AB and CA label, including the final outgoing edge. -/
def trace (b d : R → G) : G → List R → List (G × G)
  | _, [] => []
  | a, i :: w =>
    let out := a * letters b d i
    (out, (a * d i)⁻¹) :: trace b d out w

theorem faces_iff (b d : R → G) (a z : G) (w : List R) (tr : List (G × G)) :
    Faces b d a w tr z ↔
      tr = trace b d a w ∧ z = a * eval (letters b d) w := by
  induction w generalizing a tr with
  | nil => cases tr <;> simp [Faces, trace]
  | cons i w ih =>
    cases tr with
    | nil => simp [Faces, trace]
    | cons p tr =>
      obtain ⟨out, c⟩ := p
      rw [Faces, ← and_assoc, eliminate_CA, ih, trace, eval_cons]
      simp only [List.cons.injEq, Prod.mk.injEq, letters, mul_assoc]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, htr, hz⟩
        exact ⟨⟨⟨rfl, rfl⟩, htr⟩, by simpa [mul_assoc] using hz⟩
      · rintro ⟨⟨⟨rfl, rfl⟩, htr⟩, hz⟩
        exact ⟨⟨rfl, rfl⟩, htr, by simpa [mul_assoc] using hz⟩

theorem cycle_iff (b d : R → G) (a : G) (w : List R) (tr : List (G × G)) :
    Faces b d a w tr a ↔ tr = trace b d a w ∧ eval (letters b d) w = 1 := by
  rw [faces_iff]
  simp

/-- A family of face assignments, with one start edge per variable and two
BC labels per row. For nonempty cycles the last outgoing edge equals the start. -/
structure Frame (V R : Type*) (G : Type) where
  a : V → G
  b : R → G
  d : R → G
  tr : V → List (G × G)

def Satisfies (words : V → List R) (f : Frame V R G) : Prop :=
  ∀ v, Faces f.b f.d (f.a v) (words v) (f.tr v) (f.a v)

def Relators (words : V → List R) (q : R → G) : Prop :=
  ∀ v, eval q (words v) = 1

theorem simultaneous_iff (words : V → List R) (f : Frame V R G) :
    Satisfies words f ↔
      f.tr = (fun v => trace f.b f.d (f.a v) (words v)) ∧
      Relators words (letters f.b f.d) := by
  unfold Satisfies
  simp only [cycle_iff, forall_and, funext_iff, Relators]

def rebuild (words : V → List R) (a : V → G) (b q : R → G) : Frame V R G :=
  ⟨a, b, recover b q, fun v => trace b (recover b q) (a v) (words v)⟩

theorem rebuild_iff (words : V → List R) (a : V → G) (b q : R → G) :
    Satisfies words (rebuild words a b q) ↔ Relators words q := by
  rw [simultaneous_iff]
  simp [rebuild]

theorem rebuild_unique {words : V → List R} {f : Frame V R G} (h : Satisfies words f) :
    rebuild words f.a f.b (letters f.b f.d) = f := by
  have ht := ((simultaneous_iff words f).mp h).1
  simp only [rebuild, recover_letters, ← ht]

/-- Equivalence on the whole solution type. The two free factors are
independent. The last factor has only the ordered positive relators. -/
def cycleEquiv (words : V → List R) (G : Type) [Group G] :
    {f : Frame V R G // Satisfies words f} ≃
      (V → G) × (R → G) × {q : R → G // Relators words q} where
  toFun f := (f.val.a, f.val.b,
    ⟨letters f.val.b f.val.d, ((simultaneous_iff words f.val).mp f.property).2⟩)
  invFun p := ⟨rebuild words p.1 p.2.1 p.2.2.val,
    (rebuild_iff _ _ _ _).mpr p.2.2.property⟩
  left_inv f := Subtype.ext (rebuild_unique f.property)
  right_inv p := by
    obtain ⟨a, b, q, hq⟩ := p
    simp [rebuild]

/-- Fixing one edge of each color-pair type AB and BC removes exactly one
coordinate from each free family. -/
noncomputable def fill (v₀ : V) (a : {v // v ≠ v₀} → G) (v : V) : G := by
  classical
  exact if h : v = v₀ then 1 else a ⟨v, h⟩

@[simp] theorem fill_base (v₀ : V) (a : {v // v ≠ v₀} → G) : fill v₀ a v₀ = 1 := by
  simp [fill]

@[simp] theorem fill_subtype (v₀ : V) (a : {v // v ≠ v₀} → G) (v : {v // v ≠ v₀}) :
    fill v₀ a v.val = a v := by
  simp [fill, v.property]

theorem fill_restrict (v₀ : V) (a : V → G) (ha : a v₀ = 1) :
    fill v₀ (fun v => a v.val) = a := by
  funext v
  by_cases hv : v = v₀
  · simp [hv, ha]
  · simp [fill, hv]

def Anchored (words : V → List R) (v₀ : V) (i₀ : R) (f : Frame V R G) : Prop :=
  Satisfies words f ∧ f.a v₀ = 1 ∧ f.b i₀ = 1

noncomputable def treeEquiv (words : V → List R) (v₀ : V) (i₀ : R) (G : Type) [Group G] :
    {f : Frame V R G // Anchored words v₀ i₀ f} ≃
      ({v // v ≠ v₀} → G) × ({i // i ≠ i₀} → G) × {q : R → G // Relators words q} where
  toFun f := (fun v => f.val.a v.val, fun i => f.val.b i.val,
    ⟨letters f.val.b f.val.d, ((simultaneous_iff words f.val).mp f.property.1).2⟩)
  invFun p := ⟨rebuild words (fill v₀ p.1) (fill i₀ p.2.1) p.2.2.val,
    (rebuild_iff _ _ _ _).mpr p.2.2.property, fill_base _ _, fill_base _ _⟩
  left_inv f := by
    apply Subtype.ext
    simp only [fill_restrict _ _ f.property.2.1, fill_restrict _ _ f.property.2.2]
    exact rebuild_unique f.property.1
  right_inv p := by
    obtain ⟨a, b, q, hq⟩ := p
    simp [rebuild]

section Links

/-- Generator x has n(x)+1 pairs, each with a positive occurrence followed
by a negative occurrence. This includes the single-pair case. -/
structure Occ (n : X → ℕ) where
  gen : X
  idx : Fin (n gen + 1)
  pos : Bool

inductive Cycle (n : X → ℕ) (W : Type*) where
  | word (w : W)
  | inside (x : X) (i : Fin (n x + 1))
  | across (x : X) (i : Fin (n x))
  | common

variable {n : X → ℕ}

/-- Last negative followed by first positive, once per generator in list order. -/
def commonList (n : X → ℕ) (xs : List X) : List (Occ n) :=
  xs.flatMap fun x => [⟨x, Fin.last (n x), false⟩, ⟨x, 0, true⟩]

def spelling (words : W → List (Occ n)) (xs : List X) : Cycle n W → List (Occ n)
  | .word w => words w
  | .inside x i => [⟨x, i, true⟩, ⟨x, i, false⟩]
  | .across x i => [⟨x, i.castSucc, false⟩, ⟨x, i.succ, true⟩]
  | .common => commonList n xs

def signed (n : X → ℕ) (u : X → G) (r : Occ n) : G :=
  if r.pos then u r.gen else (u r.gen)⁻¹

def first (q : Occ n → G) (x : X) : G := q ⟨x, 0, true⟩

@[simp] theorem first_signed (n : X → ℕ) (u : X → G) : first (signed n u) = u := rfl

def PrivateLinks (q : Occ n → G) : Prop :=
  (∀ x i, q ⟨x, i, true⟩ * q ⟨x, i, false⟩ = 1) ∧
  (∀ x (i : Fin (n x)), q ⟨x, i.castSucc, false⟩ * q ⟨x, i.succ, true⟩ = 1)

theorem signed_private (n : X → ℕ) (u : X → G) : PrivateLinks (signed n u) := by
  simp [PrivateLinks, signed]

theorem private_iff (q : Occ n → G) : PrivateLinks q ↔ q = signed n (first q) := by
  constructor
  · rintro ⟨h, k⟩
    have pos (x : X) (i : Fin (n x + 1)) : q ⟨x, i, true⟩ = first q x := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        exact (mul_eq_one_iff_inv_eq.mp (k x i)).symm.trans
          ((mul_eq_one_iff_eq_inv.mp (h x i.castSucc)).symm.trans ih)
    funext r
    obtain ⟨x, i, _ | _⟩ := r
    · exact (mul_eq_one_iff_inv_eq.mp (h x i)).symm.trans (congrArg Inv.inv (pos x i))
    · exact pos x i
  · intro h
    rw [h]
    exact signed_private _ _

theorem common_cancels (n : X → ℕ) (u : X → G) (xs : List X) :
    eval (signed n u) (commonList n xs) = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change eval (signed n u)
      (⟨x, Fin.last (n x), false⟩ :: ⟨x, 0, true⟩ :: commonList n xs) = 1
    rw [eval_cons, eval_cons, ih]
    simp [signed]

/-- All private links force alternating inverse copies. The common λ word
then cancels with no new relation on the original generators. -/
theorem spelling_iff (words : W → List (Occ n)) (xs : List X) (q : Occ n → G) :
    Relators (spelling words xs) q ↔
      q = signed n (first q) ∧ Relators words (signed n (first q)) := by
  constructor
  · intro h
    have hp : PrivateLinks q := by
      constructor
      · intro x i
        simpa [spelling] using h (.inside x i)
      · intro x i
        simpa [spelling] using h (.across x i)
    have he := (private_iff q).mp hp
    exact ⟨he, by rw [← he]; exact fun w => h (.word w)⟩
  · rintro ⟨he, hw⟩
    rw [he]
    intro v
    cases v with
    | word w => exact hw w
    | inside x i => simp [spelling, signed]
    | across x i => simp [spelling, signed]
    | common => exact common_cancels _ _ _

def linksEquiv (words : W → List (Occ n)) (xs : List X) (G : Type) [Group G] :
    {q : Occ n → G // Relators (spelling words xs) q} ≃
      {u : X → G // Relators words (signed n u)} where
  toFun q := ⟨first q.val, ((spelling_iff words xs q.val).mp q.property).2⟩
  invFun u := ⟨signed n u.val, (spelling_iff _ _ _).mpr ⟨rfl, u.property⟩⟩
  left_inv q := Subtype.ext ((spelling_iff words xs q.val).mp q.property).1.symm
  right_inv _ := rfl

/-- Both eliminations and the tree normalization in a single equivalence. -/
noncomputable def orderedEquiv (words : W → List (Occ n)) (xs : List X)
    (v₀ : Cycle n W) (i₀ : Occ n) (G : Type) [Group G] :
    {f : Frame (Cycle n W) (Occ n) G // Anchored (spelling words xs) v₀ i₀ f} ≃
      ({v // v ≠ v₀} → G) × ({i // i ≠ i₀} → G) ×
        {u : X → G // Relators words (signed n u)} :=
  (treeEquiv (spelling words xs) v₀ i₀ G).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (linksEquiv words xs G)))

end Links

section RealLinks

variable {k : ℕ}

/-- There are k pairs, k middle links, and k+1 boundary links. The two
endpoint links are identified with the common parameter a. -/
def RealPairs (l a : ℝ) (y z m : Fin k → ℝ) (s : Fin (k+1) → ℝ) : Prop :=
  s 0 = a ∧ s (Fin.last k) = a ∧
  ∀ i, s i.castSucc + y i + m i = l ∧ m i + z i + s i.succ = l

/-- All pairs except possibly e have equal word values. The two endpoints
propagate in opposite directions to force equality at e as well. -/
theorem real_pairs_iff (l a : ℝ) (y z m : Fin k → ℝ) (s : Fin (k+1) → ℝ)
    (e : Fin k) (ordinary : ∀ i, i ≠ e → y i = z i) :
    RealPairs l a y z m s ↔
      (∀ i, s i = a) ∧ (∀ i, y i = z i) ∧ (∀ i, m i = l - a - y i) := by
  constructor
  · rintro ⟨hs, ht, rows⟩
    have stay (i : Fin k) (h : i ≠ e) : s i.succ = s i.castSucc := by
      linarith [(rows i).1, (rows i).2, ordinary i h]
    have before (i : Fin (k+1)) : i.val ≤ e.val → s i = a := by
      induction i using Fin.induction with
      | zero => exact fun _ => hs
      | succ i ih =>
        intro hi
        rw [stay i (by intro he; subst i; simp at hi)]
        exact ih (by simpa using (show i.val ≤ e.val from by
          rw [Fin.val_succ] at hi
          omega))
    have after (i : Fin (k+1)) : e.val < i.val → s i = a := by
      induction i using Fin.reverseInduction with
      | last => exact fun _ => ht
      | cast i ih =>
        intro hi
        rw [← stay i (by intro he; subst i; simp at hi)]
        exact ih (by simpa using (show e.val < i.val + 1 from by
          rw [Fin.val_castSucc] at hi
          omega))
    have flat (i : Fin (k+1)) : s i = a :=
      (le_or_gt i.val e.val).elim (before i) (after i)
    exact ⟨flat, fun i => by linarith [(rows i).1, (rows i).2, flat i.castSucc, flat i.succ],
      fun i => by linarith [(rows i).1, flat i.castSucc]⟩
  · rintro ⟨flat, agree, mid⟩
    refine ⟨flat _, flat _, fun i => ?_⟩
    rw [flat, flat, mid, agree]
    constructor <;> linarith

/-- Exact pyramid inequalities, including the apex and any nonnegative dilation. -/
theorem bounded_pairs_iff (l a : ℝ) (y z m : Fin k → ℝ) (s : Fin (k+1) → ℝ)
    (e : Fin k) (ordinary : ∀ i, i ≠ e → y i = z i) :
    (RealPairs l a y z m s ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, 0 ≤ m i) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ z i)) ↔
    ((0 ≤ a ∧ a ≤ l) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ l - a) ∧
      (∀ i, s i = a) ∧ (∀ i, y i = z i) ∧ (∀ i, m i = l - a - y i)) := by
  rw [real_pairs_iff l a y z m s e ordinary]
  constructor
  · rintro ⟨⟨flat, agree, mid⟩, hs, hm, hy, _⟩
    exact ⟨⟨by linarith [flat 0, hs 0], by linarith [hy e, hm e, mid e]⟩,
      fun i => ⟨hy i, by linarith [hm i, mid i]⟩, flat, agree, mid⟩
  · rintro ⟨⟨ha, _⟩, box, flat, agree, mid⟩
    exact ⟨⟨flat, agree, mid⟩, fun i => by rw [flat]; exact ha,
      fun i => by linarith [(box i).2, mid i], fun i => (box i).1,
      fun i => by rw [← agree]; exact (box i).1⟩

theorem real_walk_perm {L M : List (ℝ × ℝ)} (h : L.Perm M) (a : ℝ) :
    L.foldl step a = M.foldl step a := by
  rw [walk_real, walk_real, (h.map (fun p => p.1 - p.2)).sum_eq]

/-- The real constraints of an occurrence cycle are equality of its values. -/
def ConstantOn (t : R → ℝ) (u : List R) : Prop :=
  ∀ i ∈ u, ∀ j ∈ u, t i = t j

theorem constant_append_iff (t : R → ℝ) (u v : List R) {i j : R}
    (hi : i ∈ u) (hj : j ∈ v) :
    ConstantOn t (u ++ v) ↔ ConstantOn t u ∧ ConstantOn t v ∧ t i = t j := by
  constructor
  · intro h
    have hu (r) (hr : r ∈ u) := List.mem_append_left v hr
    have hv (r) (hr : r ∈ v) := List.mem_append_right u hr
    exact ⟨fun r hr s hs => h r (hu r hr) s (hu s hs),
      fun r hr s hs => h r (hv r hr) s (hv s hs), h i (hu _ hi) j (hv _ hj)⟩
  · rintro ⟨hu, hv, eq⟩
    have hx (r) (hr : r ∈ u ++ v) : t r = t i := by
      rcases List.mem_append.mp hr with hl | hr
      · exact hu r hl i hi
      · exact (hv r hr j hj).trans eq.symm
    exact fun r hr s hs => (hx r hr).trans (hx s hs).symm

/-- Two cycles can be spliced with no change in the real system whenever the
exceptional pair crosses them. The same occurrence values work in both directions. -/
theorem real_merge (t : R → ℝ) (u v : List R) (p q : Fin k → R)
    (l a : ℝ) (m : Fin k → ℝ) (s : Fin (k+1) → ℝ)
    (e : Fin k) (hp : p e ∈ u) (hq : q e ∈ v)
    (ordinary : ∀ i, i ≠ e → t (p i) = t (q i)) :
    (RealPairs l a (t ∘ p) (t ∘ q) m s ∧ ConstantOn t u ∧ ConstantOn t v) ↔
      (RealPairs l a (t ∘ p) (t ∘ q) m s ∧ ConstantOn t (u ++ v)) := by
  rw [constant_append_iff t u v hp hq]
  constructor
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, hu, hv, ((real_pairs_iff _ _ _ _ _ _ e ordinary).mp h).2.1 e⟩
  · exact fun ⟨h, hu, hv, _⟩ => ⟨h, hu, hv⟩

end RealLinks

/-- Concatenation retains the product of the two ordered evaluations. -/
theorem group_merge (q : R → G) (u v : List R) :
    eval q (u ++ v) = 1 ↔ eval q u = (eval q v)⁻¹ := by
  rw [eval_append, mul_eq_one_iff_eq_inv]

/-- Two split relations imply the joined one. The converse can fail already
for two singletons in any nontrivial test group. -/
theorem split_implies_merge (q : R → G) (u v : List R)
    (hu : eval q u = 1) (hv : eval q v = 1) : eval q (u ++ v) = 1 := by
  rw [eval_append, hu, hv, one_mul]

theorem merge_strict (g : G) (hg : g ≠ 1) :
    ∃ q : Bool → G, eval q ([true] ++ [false]) = 1 ∧ eval q [true] ≠ 1 := by
  refine ⟨fun b => if b then g else g⁻¹, ?_⟩
  simp [hg]

theorem switch_conjugacy (q : R → G) (u v : List R) (a b t : G)
    (hu : eval q u = t⁻¹ * a) (hv : eval q v = t * b⁻¹) :
    eval q (u ++ v) = 1 ↔ t⁻¹ * a * t = b := by
  rw [eval_append, hu, hv, joined_case]


section Naturality

variable {H J : Type} [Group H] [Group J]

def Frame.post (f : Frame V R G) (φ : G →* H) : Frame V R H :=
  ⟨φ ∘ f.a, φ ∘ f.b, φ ∘ f.d, fun v => (f.tr v).map (Prod.map φ φ)⟩

theorem post_faces (φ : G →* H) {b d : R → G} {a z : G}
    {w : List R} {tr : List (G × G)} (h : Faces b d a w tr z) :
    Faces (φ ∘ b) (φ ∘ d) (φ a) w (tr.map (Prod.map φ φ)) (φ z) := by
  induction w generalizing a tr with
  | nil =>
    cases tr with
    | nil => exact congrArg φ (show z = a from h)
    | cons => exact False.elim h
  | cons i w ih =>
    cases tr with
    | nil => exact False.elim h
    | cons p tr =>
      obtain ⟨out, c⟩ := p
      rw [Faces] at h
      refine ⟨?_, ?_, ih h.2.2⟩
      · simpa only [Function.comp_apply, map_mul, map_one] using congrArg φ h.1
      · simpa only [Function.comp_apply, map_mul, map_one] using congrArg φ h.2.1

theorem post_eval (φ : G →* H) (q : R → G) (w : List R) :
    eval (φ ∘ q) w = φ (eval q w) :=
  List.prod_map_hom w q φ

variable {n : X → ℕ} {words : W → List (Occ n)} {xs : List X}
variable {v₀ : Cycle n W} {i₀ : Occ n}

/-- Solutions of the triangular faces in the tree frame. -/
abbrev Triangles (words : W → List (Occ n)) (xs : List X) (v₀ : Cycle n W)
    (i₀ : Occ n) (G : Type) [Group G] :=
  {f : Frame (Cycle n W) (Occ n) G // Anchored (spelling words xs) v₀ i₀ f}

/-- Signed word solutions and the two independent families of free labels. -/
abbrev Reduced (words : W → List (Occ n)) (v₀ : Cycle n W)
    (i₀ : Occ n) (G : Type) [Group G] :=
  ({v // v ≠ v₀} → G) × ({i // i ≠ i₀} → G) × {u : X → G // Relators words (signed n u)}

def postTriangles (φ : G →* H) (p : Triangles words xs v₀ i₀ G) :
    Triangles words xs v₀ i₀ H :=
  ⟨p.val.post φ, fun v => post_faces φ (p.property.1 v),
    (congrArg φ p.property.2.1).trans (map_one _),
    (congrArg φ p.property.2.2).trans (map_one _)⟩

theorem post_signed (φ : G →* H) (n : X → ℕ) (u : X → G) :
    signed n (φ ∘ u) = φ ∘ signed n u := by
  funext r
  obtain ⟨x, i, _ | _⟩ := r <;> simp [signed]

def postReduced (φ : G →* H) (q : Reduced words v₀ i₀ G) : Reduced words v₀ i₀ H :=
  (φ ∘ q.1, φ ∘ q.2.1, ⟨φ ∘ q.2.2.val, fun w => by
    rw [post_signed, post_eval, q.2.2.property w, map_one]⟩)

theorem postReduced_comp (φ : G →* H) (ψ : H →* J) (q : Reduced words v₀ i₀ G) :
    postReduced (ψ.comp φ) q = postReduced ψ (postReduced φ q) := rfl

/-- The elimination equivalences are natural in the test group. -/
theorem ordered_natural (φ : G →* H) (p : Triangles words xs v₀ i₀ G) :
    orderedEquiv words xs v₀ i₀ H (postTriangles φ p) =
      postReduced φ (orderedEquiv words xs v₀ i₀ G p) := by
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  funext x
  change φ (p.val.d ⟨x, 0, true⟩) * (φ (p.val.b ⟨x, 0, true⟩))⁻¹ =
    φ (p.val.d ⟨x, 0, true⟩ * (p.val.b ⟨x, 0, true⟩)⁻¹)
  rw [map_mul, map_inv]

/-- Universal property specifying the group presented by the triangular system. -/
def PresentsTriangles (p : Triangles words xs v₀ i₀ G) : Prop :=
  ∀ (T : Type) [Group T], Function.Bijective (fun φ : G →* T => postTriangles φ p)

/-- Universal property specifying the group presented by the reduced words. -/
def PresentsReduced (q : Reduced words v₀ i₀ G) : Prop :=
  ∀ (T : Type) [Group T], Function.Bijective (fun φ : G →* T => postReduced φ q)

theorem presents_iff (p : Triangles words xs v₀ i₀ G) :
    PresentsTriangles p ↔ PresentsReduced (orderedEquiv words xs v₀ i₀ G p) := by
  unfold PresentsTriangles PresentsReduced
  refine forall_congr' fun T => forall_congr' fun _ => ?_
  rw [← Function.Bijective.of_comp_iff' (orderedEquiv words xs v₀ i₀ T).bijective]
  simp only [Function.comp_def, ordered_natural]

/-- Consequently any groups with these two presentation properties are
isomorphic. This conclusion uses naturality, beyond a count of solutions. -/
theorem presented_iso {p : Triangles words xs v₀ i₀ G} {q : Reduced words v₀ i₀ H}
    (hp : PresentsTriangles p) (hq : PresentsReduced q) : Nonempty (G ≃* H) := by
  have hp' := (presents_iff p).mp hp
  let r := orderedEquiv words xs v₀ i₀ G p
  obtain ⟨f, hf⟩ := (hp' H).surjective q
  obtain ⟨g, hg⟩ := (hq G).surjective r
  change postReduced f r = q at hf
  change postReduced g q = r at hg
  refine ⟨f.toMulEquiv g ((hp' G).injective ?_) ((hq H).injective ?_)⟩
  · change postReduced (g.comp f) r = r
    rw [postReduced_comp, hf, hg]
  · change postReduced (f.comp g) q = q
    rw [postReduced_comp, hg, hf]

end Naturality

section Concrete
open PresentedGroup

variable {A B : Type} {n : A → ℕ}

/-- Use the sum of the two remaining free index sets and the original
generator alphabet. Only the last summand appears in the relations. -/
abbrev Alphabet (v₀ : Cycle n B) (i₀ : Occ n) :=
  {v // v ≠ v₀} ⊕ {i // i ≠ i₀} ⊕ A

def original (v₀ : Cycle n B) (i₀ : Occ n) (x : A) : FreeGroup (Alphabet v₀ i₀) :=
  FreeGroup.of (.inr (.inr x))

def relations (words : B → List (Occ n)) (v₀ : Cycle n B) (i₀ : Occ n) :
    Set (FreeGroup (Alphabet v₀ i₀)) :=
  Set.range (fun w => eval (signed n (original v₀ i₀)) (words w))

abbrev WordGroup (words : B → List (Occ n)) (v₀ : Cycle n B) (i₀ : Occ n) :=
  PresentedGroup (relations words v₀ i₀)

def canonical (words : B → List (Occ n)) (v₀ : Cycle n B) (i₀ : Occ n) :
    Reduced words v₀ i₀ (WordGroup words v₀ i₀) :=
  (fun v => of (.inl v), fun i => of (.inr (.inl i)), ⟨fun x => of (.inr (.inr x)), by
    intro w
    let φ := mk (relations words v₀ i₀)
    change eval (signed n (φ ∘ original v₀ i₀)) (words w) = 1
    rw [post_signed, post_eval]
    exact one_of_mem (rels := relations words v₀ i₀) ⟨w, rfl⟩⟩)

variable {words : B → List (Occ n)} {v₀ : Cycle n B} {i₀ : Occ n}

def assign (q : Reduced words v₀ i₀ G) : Alphabet v₀ i₀ → G
  | .inl v => q.1 v
  | .inr (.inl i) => q.2.1 i
  | .inr (.inr x) => q.2.2.val x

theorem assign_valid (q : Reduced words v₀ i₀ G) :
    ∀ r ∈ relations words v₀ i₀, FreeGroup.lift (assign q) r = 1 := by
  rintro _ ⟨w, rfl⟩
  have h : FreeGroup.lift (assign q) ∘ original v₀ i₀ = q.2.2.val := by
    funext x
    simp [original, assign]
  rw [← post_eval, ← post_signed, h]
  exact q.2.2.property w

theorem canonical_presents (words : B → List (Occ n)) (v₀ : Cycle n B) (i₀ : Occ n) :
    PresentsReduced (canonical words v₀ i₀) := by
  intro T _
  constructor
  · intro f g h
    apply PresentedGroup.ext
    rintro (v | i | x)
    · exact congrArg (fun q : Reduced words v₀ i₀ T => q.1 v) h
    · exact congrArg (fun q : Reduced words v₀ i₀ T => q.2.1 i) h
    · exact congrArg (fun q : Reduced words v₀ i₀ T => q.2.2.val x) h
  · intro q
    refine ⟨toGroup (assign_valid q), Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))⟩
    · funext v
      exact toGroup.of (assign_valid q) (x := .inl v)
    · funext i
      exact toGroup.of (assign_valid q) (x := .inr (.inl i))
    · funext x
      exact toGroup.of (assign_valid q) (x := .inr (.inr x))

/-- An explicit presentation representing the original, tree-normalized
triangle equations over every test group. -/
noncomputable def canonicalTriangles (words : B → List (Occ n)) (xs : List A)
    (v₀ : Cycle n B) (i₀ : Occ n) :
    Triangles words xs v₀ i₀ (WordGroup words v₀ i₀) :=
  (orderedEquiv words xs v₀ i₀ _).symm (canonical words v₀ i₀)

theorem canonical_triangles_present (words : B → List (Occ n)) (xs : List A)
    (v₀ : Cycle n B) (i₀ : Occ n) :
    PresentsTriangles (canonicalTriangles words xs v₀ i₀) := by
  rw [presents_iff, canonicalTriangles, Equiv.apply_symm_apply]
  exact canonical_presents _ _ _

theorem iso_wordGroup {xs : List A} {p : Triangles words xs v₀ i₀ G}
    (hp : PresentsTriangles p) : Nonempty (G ≃* WordGroup words v₀ i₀) :=
  presented_iso hp (canonical_presents _ _ _)

end Concrete

section Pyramid

variable {n : X → ℕ}

/-- The old word labels identify repetitions before solving any rows. -/
def OneException (label : Occ n → W) : Prop :=
  ∀ x, ∃ e : Fin (n x + 1), ∀ i, i ≠ e → label ⟨x, i, true⟩ = label ⟨x, i, false⟩

/-- The effective word parameters are the quotient by old identifications
and by the pair identifications forced by closing each sequence. -/
def Join (label : Occ n → W) (r s : Occ n) : Prop :=
  label r = label s ∨ ∃ x i, r = ⟨x, i, true⟩ ∧ s = ⟨x, i, false⟩

abbrev Coord (label : Occ n → W) := Quot (Join label)

structure Weights (n : X → ℕ) where
  a : ℝ
  t : Occ n → ℝ
  m : ∀ x, Fin (n x + 1) → ℝ
  s : ∀ x, Fin (n x + 2) → ℝ

/-- Simultaneous equations, including both endpoint constraints on every
sequence. Nonnegativity and the row sums impose the remaining upper bounds. -/
structure Feasible (l : ℝ) (label : Occ n → W) (f : Weights n) : Prop where
  common : 0 ≤ f.a ∧ f.a ≤ l
  repeated : ∀ r s, label r = label s → f.t r = f.t s
  rows : ∀ x, RealPairs l f.a (fun i => f.t ⟨x, i, true⟩) (fun i => f.t ⟨x, i, false⟩)
    (f.m x) (f.s x)
  values : ∀ r, 0 ≤ f.t r
  middle : ∀ x i, 0 ≤ f.m x i
  even : ∀ x i, 0 ≤ f.s x i

structure Normal (l : ℝ) (label : Occ n → W) (f : Weights n) : Prop where
  common : 0 ≤ f.a ∧ f.a ≤ l
  forced : ∀ r s, Join label r s → f.t r = f.t s
  box : ∀ r, 0 ≤ f.t r ∧ f.t r ≤ l - f.a
  middle : ∀ x i, f.m x i = l - f.a - f.t ⟨x, i, true⟩
  even : ∀ x i, f.s x i = f.a

theorem normal_iff (l : ℝ) {label : Occ n → W} (h : OneException label) (f : Weights n) :
    Feasible l label f ↔ Normal l label f := by
  constructor
  · intro hf
    have data (x : X) :
        (∀ i, f.s x i = f.a) ∧ (∀ i, f.t ⟨x, i, true⟩ = f.t ⟨x, i, false⟩) ∧
          (∀ i, f.m x i = l - f.a - f.t ⟨x, i, true⟩) := by
      obtain ⟨e, he⟩ := h x
      exact (real_pairs_iff _ _ _ _ _ _ e (fun i hi => hf.repeated _ _ (he i hi))).mp (hf.rows x)
    refine ⟨hf.common, ?_, ?_, fun x => (data x).2.2, fun x => (data x).1⟩
    · rintro r s (hrs | ⟨x, i, rfl, rfl⟩)
      · exact hf.repeated r s hrs
      · exact (data x).2.1 i
    · intro r
      refine ⟨hf.values r, ?_⟩
      obtain ⟨x, i, _ | _⟩ := r <;>
        linarith [(data x).2.2 i, (data x).2.1 i, hf.middle x i]
  · intro hn
    refine ⟨hn.common, fun r s hrs => hn.forced r s (Or.inl hrs), ?_,
      fun r => (hn.box r).1, ?_, fun x i => by rw [hn.even]; exact hn.common.1⟩
    · intro x
      have agree (i : Fin (n x + 1)) : f.t ⟨x, i, true⟩ = f.t ⟨x, i, false⟩ :=
        hn.forced _ _ (Or.inr ⟨x, i, rfl, rfl⟩)
      exact (real_pairs_iff _ _ _ _ _ _ 0 (fun i _ => agree i)).mpr
        ⟨hn.even x, agree, hn.middle x⟩
    · exact fun x i => by linarith [hn.middle x i, (hn.box ⟨x, i, true⟩).2]

def InPyramid (l : ℝ) (label : Occ n → W) (p : ℝ × (Coord label → ℝ)) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ l) ∧ ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ l - p.1

def extend (l : ℝ) (label : Occ n → W) (p : ℝ × (Coord label → ℝ)) : Weights n :=
  ⟨p.1, fun r => p.2 (Quot.mk (Join label) r),
   fun x i => l - p.1 - p.2 (Quot.mk (Join label) ⟨x, i, true⟩),
   fun _ _ => p.1⟩

theorem normal_extend (l : ℝ) (label : Occ n → W) (p : ℝ × (Coord label → ℝ))
    (hp : InPyramid l label p) : Normal l label (extend l label p) :=
  ⟨hp.1, fun _ _ h => congrArg p.2 (Quot.sound h),
    fun r => hp.2 (Quot.mk (Join label) r), fun _ _ => rfl, fun _ _ => rfl⟩

/-- Global coordinates, with the effective dimension given by the quotient.
The inverse consists solely of copying coordinates and taking l-a-y. -/
def pyramidEquiv (l : ℝ) {label : Occ n → W} (h : OneException label) :
    {f : Weights n // Feasible l label f} ≃
      {p : ℝ × (Coord label → ℝ) // InPyramid l label p} where
  toFun f :=
    let hn := (normal_iff l h f.val).mp f.property
    ⟨(f.val.a, Quot.lift f.val.t hn.forced),
      hn.common, fun j => Quot.inductionOn j (fun r => hn.box r)⟩
  invFun p := ⟨extend l label p.val,
    (normal_iff l h _).mpr (normal_extend l label _ p.property)⟩
  left_inv f := by
    obtain ⟨⟨a, t, m, s⟩, hf⟩ := f
    have hn := (normal_iff l h _).mp hf
    have hm : m = fun x i => l - a - t ⟨x, i, true⟩ := funext fun x => funext (hn.middle x)
    have hs : s = fun _ _ => a := funext fun x => funext (hn.even x)
    subst m s
    rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext j
    exact Quot.inductionOn j (fun _ => rfl)


/-- Merge the old label v into u, leaving all other labels unchanged. -/
noncomputable def splice (label : Occ n → W) (u v : W) (r : Occ n) : W := by
  classical
  exact if label r = v then u else label r

/-- The full real solution set is unchanged when a pair crosses the two
merged labels. Neither the occurrence weights nor the links are relabelled. -/
theorem splice_iff (l : ℝ) {label : Occ n → W} (h : OneException label)
    (u v : W) (x : X) (i : Fin (n x + 1))
    (hu : label ⟨x, i, true⟩ = u) (hv : label ⟨x, i, false⟩ = v) (f : Weights n) :
    Feasible l (splice label u v) f ↔ Feasible l label f := by
  classical
  constructor
  · intro hs
    refine ⟨hs.common, ?_, hs.rows, hs.values, hs.middle, hs.even⟩
    intro r s hrs
    exact hs.repeated r s (by simp only [splice, hrs])
  · intro hf
    refine ⟨hf.common, ?_, hf.rows, hf.values, hf.middle, hf.even⟩
    have bridge : f.t ⟨x, i, true⟩ = f.t ⟨x, i, false⟩ :=
      ((normal_iff l h f).mp hf).forced _ _ (Or.inr ⟨x, i, rfl, rfl⟩)
    have cross (r s : Occ n) (hr : label r = u) (hs : label s = v) : f.t r = f.t s :=
      (hf.repeated _ _ (hr.trans hu.symm)).trans
        (bridge.trans (hf.repeated _ _ (hv.trans hs.symm)))
    intro r s eq
    unfold splice at eq
    split at eq <;> split at eq
    · rename_i hr hs
      exact hf.repeated _ _ (hr.trans hs.symm)
    · rename_i hr _
      exact (cross s r eq.symm hr).symm
    · rename_i _ hs
      exact cross r s eq hs
    · exact hf.repeated _ _ eq

def Integral (a : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = a

theorem integral_sub {a b : ℝ} (ha : Integral a) (hb : Integral b) : Integral (a - b) := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact ⟨i - j, Int.cast_sub i j⟩

def IntegralWeights (f : Weights n) : Prop :=
  Integral f.a ∧ (∀ r, Integral (f.t r)) ∧
    (∀ x i, Integral (f.m x i)) ∧ (∀ x i, Integral (f.s x i))

/-- The explicit inverse of the coordinate map preserves and reflects the
integer lattice at every integral dilation. -/
theorem extend_integral_iff {l : ℝ} (hl : Integral l) (label : Occ n → W)
    (p : ℝ × (Coord label → ℝ)) :
    IntegralWeights (extend l label p) ↔ Integral p.1 ∧ ∀ j, Integral (p.2 j) := by
  constructor
  · rintro ⟨ha, ht, _⟩
    exact ⟨ha, fun j => Quot.inductionOn j (fun r => ht r)⟩
  · rintro ⟨ha, ht⟩
    exact ⟨ha, fun r => ht (Quot.mk (Join label) r),
      fun x i => integral_sub (integral_sub hl ha) (ht (Quot.mk (Join label) ⟨x, i, true⟩)),
      fun _ _ => ha⟩

end Pyramid
end Switch.Words
