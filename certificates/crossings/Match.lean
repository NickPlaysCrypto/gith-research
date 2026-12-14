import Choice
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 1800000
variable {n : ℕ} {s : State n} {A U V E R S q : Items n} {T H : Blocks n}

/-- A pool has a member in the new query and at least two outside. -/
def Wing (E q : Items n) : Prop := ¬ Disjoint E q ∧ 2 ≤ (E \ q).card

/-- A single wide crossing or a query bridging two previous pools.
The second case uses private members of each earlier pool. -/
def Interaction (H : Blocks n) (E q : Items n) : Prop :=
  (Wing E q ∧ 2 ≤ (q \ E).card) ∨
    ∃ F ∈ H, Wing (E \ F) q ∧ Wing (F \ E) q

/-- Register a positive query for possible later use, or match the
current positive query to one available earlier query and retire it.
No occurrence can be both a registration and a match. -/
inductive Record (H : Blocks n) (q : Items n) : Bool → Blocks n → ℕ → Prop
  | skip (a : Bool) : Record H q a H 1
  | save (wide : 3 ≤ q.card) : Record H q true (insert q H) 1
  | use (E : Items n) (mem : E ∈ H) (fits : Interaction H E q) :
      Record H q true (H.erase E) 2

def Covered (U : Items n) (T H : Blocks n) :=
  ∀ R ∈ T, ∃ E ∈ H, U ∩ E = R

theorem wing (sz : 3 ≤ R.card) (one : (R ∩ q).card = 1) (sub : R ⊆ E) : Wing E q := by
  have := card_sdiff_add_card_inter R q
  have len := card_le_card (sdiff_subset_sdiff sub (Subset.refl q))
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (R ∩ q).card by omega)
  exact ⟨not_disjoint_iff.mpr ⟨x, sub (mem_inter.mp m).1,(mem_inter.mp m).2⟩,by omega⟩

theorem privatePart {F : Items n} (e : U ∩ E = R) (f : U ∩ F = S)
    (sep : Disjoint R S) : R ⊆ E \ F := by
  intro x xr
  have a := mem_inter.mp (show x ∈ U ∩ E by rwa [e])
  exact mem_sdiff.mpr ⟨a.2,fun xf => disjoint_left.mp sep xr
    (show x ∈ S by rw [← f];exact mem_inter.mpr ⟨a.1,xf⟩)⟩

theorem interaction (ht : ∀ C ∈ T, C ⊆ U ∧ 3 ≤ C.card)
    (apart : ∀ C ∈ T, ∀ D ∈ T, C ≠ D → Disjoint C D)
    (c : Covered U T H) (rt : R ∈ T) (e : U ∩ E = R)
    (one : (R ∩ q).card = 1) (mix : 3 ≤ (U ∩ q).card ∨
      ∃ S ∈ T, S ≠ R ∧ (S ∩ q).card = 1) : Interaction H E q := by
  rcases mix with big|⟨S,st,ne,two⟩
  · refine .inl ⟨wing (ht _ rt).2 one (by rw [← e];exact inter_subset_right),?_⟩
    have sub : (U ∩ q) \ E ⊆ q \ E := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
    have := card_le_card sub
    have count := card_sdiff_add_card_inter (U ∩ q) E
    rw [inter_right_comm,e,one] at count
    omega
  obtain ⟨F,fh,f⟩ := c S st
  have dis := apart _ st _ rt ne
  exact .inr ⟨F,fh,wing (ht _ rt).2 one (privatePart e f dis.symm),
    wing (ht _ st).2 two (privatePart f e dis)⟩

theorem migrate (vu : V ⊆ U) (rv : R ⊆ V) (e : U ∩ E = R) : V ∩ E = R := by
  apply Subset.antisymm
  · rw [← e];exact inter_subset_inter vu (Subset.refl _)
  exact subset_inter rv (by rw [← e];exact inter_subset_right)

theorem translate {a : Bool} {j : ℕ} {T' : Blocks n}
    (ht : ∀ C ∈ T, C ⊆ U ∧ 3 ≤ C.card)
    (apart : ∀ C ∈ T, ∀ D ∈ T, C ≠ D → Disjoint C D)
    (c : Covered U T H) (vu : V ⊆ U) (sub : ∀ C ∈ T', C ⊆ V)
    (mv : Move U T q a T' j) :
    ∃ H', Record H q a H' j ∧ Covered V T' H' := by
  cases mv with
  | keep a inc =>
    refine ⟨H,.skip a,?_⟩
    intro R rt
    obtain ⟨E,eh,e⟩ := c R (inc rt)
    exact ⟨E,eh,migrate vu (sub _ rt) e⟩
  | @store R eq three _ =>
    have sz : R ⊆ q := by rw [eq];exact inter_subset_right
    refine ⟨insert q H,.save (three.trans (card_le_card sz)),?_⟩
    intro S st
    rcases mem_insert.mp st with e|m
    · subst S
      exact ⟨q,mem_insert_self ..,migrate vu (sub _ st) eq.symm⟩
    obtain ⟨E,eh,e⟩ := c S m
    exact ⟨E,mem_insert_of_mem eh,migrate vu (sub _ st) e⟩
  | @charge R rt _ one mix =>
    obtain ⟨E,eh,e⟩ := c R rt
    refine ⟨H.erase E,.use E eh (interaction ht apart c rt e one mix),?_⟩
    intro S st
    obtain ⟨F,fh,f⟩ := c S (mem_erase.mp st).2
    exact ⟨F,mem_erase.mpr ⟨fun he => (mem_erase.mp st).1
      (by rw [← f,he,e]),fh⟩,migrate vu (sub _ st) f⟩
end GroupCutoff.Strategy.Reserve
