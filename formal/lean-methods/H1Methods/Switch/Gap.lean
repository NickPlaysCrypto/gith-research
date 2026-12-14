import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Interleaving distance for a single persistent group interval

We use the elementwise definition of a real-indexed functor to groups and
of a natural transformation to a shifted diagram. The groups can be
noncommutative. The pulse is trivial off [56,58), also at negative indices.
-/

noncomputable section
namespace Switch.Gap
universe u v

/-- A real-indexed group diagram. -/
structure Diagram where
  obj : ℝ → Type u
  grp : ∀ t, Group (obj t)
  map : ∀ {s t}, s ≤ t → (obj s →* obj t)
  map_id : ∀ t (x : obj t), map (le_refl t) x = x
  map_comp : ∀ {s t r} (h : s ≤ t) (k : t ≤ r) (x : obj s),
    map k (map h x) = map (h.trans k) x

attribute [instance] Diagram.grp

/-- A natural transformation to a shifted diagram. -/
structure Shift (A : Diagram.{u}) (B : Diagram.{v}) (δ : ℝ) where
  app : ∀ t, A.obj t →* B.obj (t + δ)
  naturality : ∀ {s t} (h : s ≤ t) (x : A.obj s),
    app t (A.map h x) = B.map (add_le_add_left h δ) (app s x)

theorem le_twice {δ : ℝ} (h : 0 ≤ δ) (t : ℝ) : t ≤ t + δ + δ := by linarith

/-- The triangle identities compare the two composites with structure maps. -/
structure Interleaving (A : Diagram.{u}) (B : Diagram.{v}) (δ : ℝ) where
  nonneg : 0 ≤ δ
  f : Shift A B δ
  g : Shift B A δ
  gf : ∀ t (x : A.obj t), g.app (t + δ) (f.app t x) = A.map (le_twice nonneg t) x
  fg : ∀ t (x : B.obj t), f.app (t + δ) (g.app t x) = B.map (le_twice nonneg t) x

def live (t : ℝ) : Prop := 56 ≤ t ∧ t < 58

variable (G : Type u) [Group G] (H : Type v) [Group H]

/-- Realize the stage as a subgroup so its elements can be read in the ambient group. -/
def stage (t : ℝ) : Subgroup G where
  carrier := {x | live t ∨ x = 1}
  one_mem' := Or.inr rfl
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl hx
    · exact Or.inl hx
    · exact Or.inl hy
    · exact Or.inr (by rw [hx, hy, one_mul])
  inv_mem' := by
    rintro x (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h, inv_one])

/-- The identity on live stages, the unique homomorphism otherwise. -/
def clip (t : ℝ) : G →* stage G t := by
  classical
  by_cases h : live t
  · exact { toFun := fun x => ⟨x, Or.inl h⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  · exact 1

theorem clip_live {t : ℝ} (h : live t) (x : G) : (clip G t x).val = x := by
  simp [clip, h]

theorem stage_trivial {t : ℝ} (h : ¬live t) (x : stage G t) : x.val = 1 :=
  x.property.resolve_left h

theorem clip_val {t : ℝ} (x : stage G t) : clip G t x.val = x := by
  apply Subtype.ext
  by_cases h : live t
  · exact clip_live G h _
  · rw [stage_trivial G h, stage_trivial G h]

variable {G H}
variable {J : Type*} [Group J]

def move (f : G →* H) (s t : ℝ) : stage G s →* stage H t :=
  (clip H t).comp (f.comp (stage G s).subtype)

theorem move_trans (f : G →* H) (g : H →* J) {s t r : ℝ}
    (h : s ≤ t) (k : t ≤ r) (x : stage G s) :
    move g t r (move f s t x) = move (g.comp f) s r x := by
  change clip J r (g (clip H t (f x.val)).val) = clip J r (g (f x.val))
  by_cases ht : live t
  · rw [clip_live H ht]
  by_cases hr : live r
  · have hs : ¬live s := fun hs => ht ⟨hs.1.trans h, lt_of_le_of_lt k hr.2⟩
    simp [stage_trivial G hs x]
  · apply Subtype.ext
    exact (stage_trivial J hr _).trans (stage_trivial J hr _).symm

variable (G) in
def pulse : Diagram.{u} where
  obj t := stage G t
  grp _ := inferInstance
  map {s t} _ := move (MonoidHom.id G) s t
  map_id _ x := clip_val G x
  map_comp h k x := move_trans (MonoidHom.id G) (MonoidHom.id G) h k x

variable (G) in
/-- On the live interval the stage group is canonically isomorphic to G. -/
def liveEquiv {t : ℝ} (h : live t) : (pulse G).obj t ≃* G :=
  (stage G t).subtype.toMulEquiv (clip G t)
    (MonoidHom.ext fun x => clip_val G x)
    (MonoidHom.ext fun x => clip_live G h x)

variable (G) in
theorem pulse_live_map {s t : ℝ} (h : s ≤ t) (hs : live s) (ht : live t)
    (x : (pulse G).obj s) :
    liveEquiv G ht ((pulse G).map h x) = liveEquiv G hs x :=
  clip_live G ht _

variable (G) in
theorem pulse_dead {t : ℝ} (ht : ¬live t) : Subsingleton ((pulse G).obj t) := by
  constructor
  intro x y
  exact Subtype.ext ((stage_trivial G ht x).trans (stage_trivial G ht y).symm)

variable (G) in
theorem pulse_dead_map {s t : ℝ} (h : s ≤ t) (hd : ¬live s ∨ ¬live t)
    (x : (pulse G).obj s) : (pulse G).map h x = 1 := by
  rcases hd with hs | ht
  · rw [(pulse_dead G hs).elim x 1, map_one]
  · exact (pulse_dead G ht).elim _ _

variable {δ : ℝ}

theorem step (h : 0 ≤ δ) (t : ℝ) : t ≤ t + δ := by linarith

/-- Shift by δ using a fixed group homomorphism, projected to each target stage. -/
def shiftHom (f : G →* H) (hn : 0 ≤ δ) : Shift (pulse G) (pulse H) δ where
  app t := move f t (t + δ)
  naturality {s t} h x :=
    (move_trans (MonoidHom.id G) f h (step hn t) x).trans
      (move_trans f (MonoidHom.id H) (step hn s) (add_le_add_left h δ) x).symm

theorem shiftHom_comp (f : G →* H) (g : H →* G) (hn : 0 ≤ δ)
    (t : ℝ) (x : stage G t) :
    (shiftHom g hn).app (t + δ) ((shiftHom f hn).app t x) =
      clip G (t + δ + δ) (g (f x.val)) :=
  move_trans f g (step hn t) (step hn (t + δ)) x

/-- An isomorphism supplies interleavings at all nonnegative shifts. -/
def ofIso (e : G ≃* H) (hn : 0 ≤ δ) : Interleaving (pulse G) (pulse H) δ where
  nonneg := hn
  f := shiftHom e.toMonoidHom hn
  g := shiftHom e.symm.toMonoidHom hn
  gf t x := by
    have h := shiftHom_comp e.toMonoidHom e.symm.toMonoidHom hn t x
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at h
    exact h
  fg t x := by
    have h := shiftHom_comp e.symm.toMonoidHom e.toMonoidHom hn t x
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] at h
    exact h

theorem long_map (h : 1 ≤ δ) (t : ℝ) (x : stage G t) :
    clip G (t + δ + δ) x.val = 1 := by
  by_cases ht : live (t + δ + δ)
  · have hs : ¬ live t := fun hs => by linarith [ht.2, hs.1]
    rw [stage_trivial G hs, map_one]
  · apply Subtype.ext
    exact stage_trivial G ht _

variable (G H) in
/-- A double shift of at least two always leaves the live interval. -/
def ofLong (h : 1 ≤ δ) : Interleaving (pulse G) (pulse H) δ where
  nonneg := zero_le_one.trans h
  f := shiftHom 1 (zero_le_one.trans h)
  g := shiftHom 1 (zero_le_one.trans h)
  gf t x := by
    exact (shiftHom_comp (1 : G →* H) (1 : H →* G) (zero_le_one.trans h) t x).trans
      ((map_one _).trans (long_map h t x).symm)
  fg t x := by
    exact (shiftHom_comp (1 : H →* G) (1 : G →* H) (zero_le_one.trans h) t x).trans
      ((map_one _).trans (long_map h t x).symm)

/-- Read an arbitrary component of a shift as a map on the ambient groups. -/
def readHom (f : Shift (pulse G) (pulse H) δ) (t : ℝ) : G →* H :=
  (stage H (t + δ)).subtype.comp ((f.app t).comp (clip G t))

/-- Naturality identifies the two components while all relevant stages are live. -/
theorem read_natural (f : Shift (pulse G) (pulse H) δ) {s t : ℝ}
    (h : s ≤ t) (hs : live s) (ht : live (t + δ)) (x : G) :
    readHom f t x = readHom f s x := by
  have eq := f.naturality h (clip G s x)
  change f.app t (clip G t (clip G s x).val) =
    clip H (t + δ) ((f.app s (clip G s x)) : stage H (s + δ)).val at eq
  rw [clip_live G hs] at eq
  change ((f.app t (clip G t x)) : stage H (t + δ)).val =
    ((f.app s (clip G s x)) : stage H (s + δ)).val
  rw [eq, clip_live H ht]

theorem read_inverse (f : Shift (pulse G) (pulse H) δ)
    (g : Shift (pulse H) (pulse G) δ) (hn : 0 ≤ δ)
    (gf : ∀ t (x : (pulse G).obj t),
      g.app (t + δ) (f.app t x) = (pulse G).map (le_twice hn t) x)
    {t : ℝ} (ht : live t) (hr : live (t + δ + δ)) :
    (readHom g t).comp (readHom f t) = MonoidHom.id G := by
  apply MonoidHom.ext
  intro x
  change readHom g t (readHom f t x) = x
  rw [← read_natural g (step hn t) ht hr]
  change ((g.app (t + δ)
    (clip H (t + δ) ((f.app t (clip G t x)) : stage H (t + δ)).val)) :
      stage G (t + δ + δ)).val = x
  erw [clip_val H (f.app t (clip G t x)), gf t (clip G t x)]
  change (clip G (t + δ + δ) (clip G t x).val).val = x
  rw [clip_live G hr, clip_live G ht]

/-- Extract an actual group isomorphism from a short interleaving. -/
def isoOfShort (i : Interleaving (pulse G) (pulse H) δ) (h : δ < 1) : G ≃* H := by
  have h₀ : live 56 := ⟨le_rfl, by linarith⟩
  have h₂ : live (56 + δ + δ) := ⟨by linarith [i.nonneg], by linarith⟩
  exact (readHom i.f 56).toMulEquiv (readHom i.g 56)
    (read_inverse i.f i.g i.nonneg i.gf h₀ h₂)
    (read_inverse i.g i.f i.nonneg i.fg h₀ h₂)

variable (G H)

theorem interleaving_iff (δ : ℝ) :
    Nonempty (Interleaving (pulse G) (pulse H) δ) ↔
      0 ≤ δ ∧ (Nonempty (G ≃* H) ∨ 1 ≤ δ) := by
  constructor
  · rintro ⟨i⟩
    refine ⟨i.nonneg, ?_⟩
    rcases lt_or_ge δ 1 with h | h
    · exact Or.inl ⟨isoOfShort i h⟩
    · exact Or.inr h
  · rintro ⟨hn, he | h⟩
    · obtain ⟨e⟩ := he
      exact ⟨ofIso e hn⟩
    · exact ⟨ofLong G H h⟩

/-- All feasible shifts, including their attained minimum. -/
def shifts : Set ℝ := {d | Nonempty (Interleaving (pulse G) (pulse H) d)}

def distance : ℝ := sInf (shifts G H)

theorem isLeast_zero (e : Nonempty (G ≃* H)) : IsLeast (shifts G H) 0 := by
  refine ⟨(interleaving_iff G H 0).mpr ⟨le_rfl, Or.inl e⟩, ?_⟩
  exact fun _ ⟨i⟩ => i.nonneg

theorem isLeast_one (h : ¬ Nonempty (G ≃* H)) : IsLeast (shifts G H) 1 := by
  refine ⟨⟨ofLong G H le_rfl⟩, ?_⟩
  exact fun d hd => ((interleaving_iff G H d).mp hd).2.resolve_left h

theorem distance_eq_zero_iff : distance G H = 0 ↔ Nonempty (G ≃* H) := by
  refine ⟨fun he => ?_, fun e => (isLeast_zero G H e).csInf_eq⟩
  by_contra hn
  have ho : distance G H = 1 := (isLeast_one G H hn).csInf_eq
  exact zero_ne_one (he.symm.trans ho)

theorem distance_eq_one_iff : distance G H = 1 ↔ ¬ Nonempty (G ≃* H) := by
  refine ⟨fun he e => ?_, fun h => (isLeast_one G H h).csInf_eq⟩
  exact zero_ne_one (((distance_eq_zero_iff G H).mpr e).symm.trans he)

theorem distance_dichotomy : distance G H = 0 ∨ distance G H = 1 := by
  by_cases h : Nonempty (G ≃* H)
  · exact Or.inl ((distance_eq_zero_iff G H).mpr h)
  · exact Or.inr ((distance_eq_one_iff G H).mpr h)

theorem distance_isLeast : IsLeast (shifts G H) (distance G H) := by
  rcases distance_dichotomy G H with h | h
  · rw [h]
    exact isLeast_zero G H ((distance_eq_zero_iff G H).mp h)
  · rw [h]
    exact isLeast_one G H ((distance_eq_one_iff G H).mp h)

/-- A guaranteed absolute error strictly below one half decides isomorphism. -/
theorem half_gap (a : ℝ) (ha : |a - distance G H| < 1 / 2) :
    a < 1 / 2 ↔ Nonempty (G ≃* H) := by
  rw [abs_lt] at ha
  constructor
  · intro h
    by_contra hn
    linarith [(distance_eq_one_iff G H).mpr hn]
  · intro h
    linarith [(distance_eq_zero_iff G H).mpr h]

end Switch.Gap
