import History
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 2000000
variable {n : ℕ}
abbrev Blocks (n : ℕ) := Finset (Items n)
def W (d b : ℕ) : ℕ := max 1 (min (d+b) (3*d + if 2*d+2 ≤ b then 1 else 0))

structure State (n : ℕ) where
  u : Items n
  f : Items n
  p : Blocks n
  t : Blocks n
  d : ℕ
  b : ℕ

variable {s : State n} {q : Items n}
def State.g (s : State n) := s.p ∪ s.t

structure Packed (U : Items n) (P T : Blocks n) : Prop where
  pairs : ∀ R ∈ P, R ⊆ U ∧ R.card = 2
  triples : ∀ R ∈ T, R ⊆ U ∧ 3 ≤ R.card
  apart : ∀ R ∈ P ∪ T, ∀ S ∈ P ∪ T, R ≠ S → Disjoint R S

structure Valid (s : State n) : Prop where
  sep : Disjoint s.u s.f
  pack : Packed s.u s.p s.t
  marks : s.t.card ≤ s.d
  spare : 1 ≤ s.b
  size : s.u.card = s.p.card + s.d + s.b

def State.admits (s : State n) (A : Items n) :=
  s.f ⊆ A ∧ A ⊆ s.u ∪ s.f ∧ A.card = s.f.card + s.p.card + s.d ∧
    ∀ R ∈ s.g, ¬ Disjoint A R

theorem sizes (h : Valid s) {R : Items n} (a : R ∈ s.g) : R ⊆ s.u ∧ 1 < R.card := by
  rcases mem_union.mp a with p|t
  · exact ⟨(h.pack.pairs _ p).1,by rw [(h.pack.pairs _ p).2]; decide⟩
  · exact ⟨(h.pack.triples _ t).1,by have := (h.pack.triples _ t).2;omega⟩

theorem groups (h : Valid s) : s.g.card = s.p.card + s.t.card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun R hp ht => by
    have := (h.pack.pairs _ hp).2
    have := (h.pack.triples _ ht).2
    omega

theorem excluding (h : Valid s) (x : Fin n) (xu : x ∈ s.u) :
    ∃ A, s.admits A ∧ x ∉ A := by
  classical
  have chooseOne : ∀ R ∈ s.g, ∃ y, y ∈ R ∧ y ≠ x := by
    intro R a
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (sizes h a).2
    by_cases e : y = x
    · exact ⟨z,hz,by grind⟩
    · exact ⟨y,hy,e⟩
  let : Nonempty (Fin n) := ⟨x⟩
  choose! rep rmem rne using chooseOne
  have inside : s.g.image rep ⊆ s.u.erase x := by
    intro y hy
    obtain ⟨R,a,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨rne _ a,(sizes h a).1 (rmem _ a)⟩
  have len := h.size
  have spare := h.spare
  have marks := h.marks
  obtain ⟨B,sub,inc,size⟩ := exists_subsuperset_card_eq (n := s.p.card+s.d) inside
    (card_image_le.trans (by rw [groups h]; omega)) (by rw [card_erase_of_mem xu]; omega)
  have inU := inc.trans (erase_subset x _)
  have df := h.sep
  refine ⟨B ∪ s.f, ⟨subset_union_right, union_subset_union inU Subset.rfl, ?_, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint (Disjoint.mono_left inU df),size]; omega
  · intro R a
    exact not_disjoint_iff.mpr ⟨rep R, mem_union_left _ (sub (mem_image_of_mem _ a)),rmem _ a⟩
  · simp only [mem_union, not_or]
    exact ⟨fun m => (mem_erase.mp (inc m)).1 rfl,disjoint_left.mp df xu⟩

theorem saturated (h : Valid s) (eq : s.d = s.t.card) {A : Items n} (ok : s.admits A)
    (x : Fin n) (xu : x ∈ s.u) (xa : x ∈ A) : ∃ R ∈ s.g, x ∈ R := by
  classical
  have chooseOne : ∀ R ∈ s.g, ∃ y, y ∈ A ∧ y ∈ R :=
    fun R a => not_disjoint_iff.mp (ok.2.2.2 R a)
  let : Nonempty (Fin n) := ⟨x⟩
  choose! rep am rm using chooseOne
  have inj : Set.InjOn rep (s.g : Set (Items n)) := by
    intro R a S b e
    by_contra ne
    exact disjoint_left.mp (h.pack.apart _ a _ b ne) (rm R a) (e.symm ▸ rm S b)
  have inU : s.g.image rep ⊆ s.u := by
    intro y m
    obtain ⟨R,a,rfl⟩ := mem_image.mp m
    exact (sizes h a).1 (rm _ a)
  have cover : s.g.image rep ∪ s.f = A := by
    apply eq_of_subset_of_card_le
    · apply union_subset _ ok.1
      exact image_subset_iff.mpr am
    · rw [card_union_of_disjoint (Disjoint.mono_left inU h.sep),
        card_image_of_injOn inj,groups h,ok.2.2.1,eq]
      omega
  rw [← cover] at xa
  obtain ⟨R,a,rfl⟩ := mem_image.mp ((mem_union.mp xa).resolve_right (disjoint_left.mp h.sep xu))
  exact ⟨R,a,rm _ a⟩

/-- An event can charge one extra unit only if it touches two tracked triples
or is a wide query touching a tracked triple. -/
def Mixed (T : Blocks n) (q : Items n) : Prop :=
  ∃ R ∈ T, ¬ Disjoint R q ∧ (3 ≤ q.card ∨ ∃ S ∈ T, S ≠ R ∧ ¬ Disjoint S q)

inductive Move (U : Items n) (T : Blocks n) (q : Items n) : Bool → Blocks n → ℕ → Prop
  | keep (a : Bool) {R} (sub : R ⊆ T) : Move U T q a R 1
  | store {R} (eq : R = U ∩ q) (three : 3 ≤ R.card) (fresh : ∀ S ∈ T, Disjoint R S) :
      Move U T q true (insert R T) 1
  | charge {R} (rt : R ∈ T) (hit : ¬ Disjoint R q)
      (one : (R ∩ q).card = 1)
      (mix : 3 ≤ (U ∩ q).card ∨ ∃ S ∈ T, S ≠ R ∧ (S ∩ q).card = 1) :
      Move U T q true (T.erase R) 2

def Answer (A q : Items n) (a : Bool) := if a then ¬ Disjoint A q else Disjoint A q

def Step (s : State n) (q : Items n) :=
  ∃ (r : State n) (a : Bool) (j : ℕ), Valid r ∧ Move s.u s.t q a r.t j ∧ r.u ⊆ s.u ∧
    s.p.card + W s.d s.b + r.t.card ≤ r.p.card + W r.d r.b + s.t.card + j ∧
    ∀ A, r.admits A → s.admits A ∧ Answer A q a

theorem still (h : Valid s) (a : Bool) (ans : ∀ A, s.admits A → Answer A q a) : Step s q :=
  ⟨s,a,1,h,.keep a Subset.rfl,Subset.rfl,by omega,fun A ok => ⟨ok,ans A ok⟩⟩
end GroupCutoff.Strategy.Reserve
