import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter
import Mathlib.Logic.Equiv.Finset

namespace Switch.Profiles
open Finset
open scoped Classical

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiset of values in a labelled row, omitting the diagonal. -/
def profile (d : ι → ι → α) (i : ι) : Multiset α :=
  (univ.erase i).val.map (d i)

/-- Columns off the diagonal where a chosen test succeeds. -/
noncomputable def hits (d : ι → ι → α) (P : α → Prop) (i : ι) : Finset ι :=
  (univ.erase i).filter fun j => P (d i j)

/-- Off-diagonal changes counted as unordered pairs, each counted once. -/
noncomputable def changes (d e : ι → ι → α) : Finset (Sym2 ι) :=
  (univ.filter fun p : ι × ι => p.1 ≠ p.2 ∧ d p.1 p.2 ≠ e p.1 p.2).image
    fun p => s(p.1, p.2)

/-- Labels whose positions in a common frame have changed. -/
noncomputable def moved (X Y : ι → β) : Finset ι :=
  univ.filter fun i => X i ≠ Y i

variable {d e : ι → ι → α} {i j k l : ι} {P : α → Prop}

theorem mem_hits : j ∈ hits d P i ↔ j ≠ i ∧ P (d i j) := by
  simp [hits]

theorem hits_card (d : ι → ι → α) (P : α → Prop) (i : ι) :
    (hits d P i).card = ((profile d i).filter P).card := by
  rw [profile, Multiset.filter_map, Multiset.card_map]
  rfl

theorem hits_eq_of_profiles (h : ∀ i, profile d i = profile e i) (P : α → Prop) (i : ι) :
    (hits d P i).card = (hits e P i).card := by
  rw [hits_card, hits_card, h i]

theorem mem_changes (hij : i ≠ j) (hne : d i j ≠ e i j) : s(i, j) ∈ changes d e := by
  exact mem_image.mpr ⟨(i, j), by simp [hij, hne], rfl⟩

theorem changes_comm (d e : ι → ι → α) : changes d e = changes e d := by
  unfold changes
  congr 1
  ext p
  simp only [mem_filter, ne_comm (a := d p.1 p.2)]

/-- A lost hit in a fixed row forces a gain in another column of that row. -/
theorem gain (cards : ∀ i, (hits d P i).card = (hits e P i).card)
    (hij : i ≠ j) (pd : P (d i j)) (pe : ¬ P (e i j)) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬ P (d i k) ∧ P (e i k) := by
  have hOld : j ∈ hits d P i := mem_hits.mpr ⟨hij.symm, pd⟩
  have hNot : j ∉ hits e P i := fun h => pe (mem_hits.mp h).2
  by_contra h
  have sub : hits e P i ⊆ hits d P i := by
    intro k hk
    obtain ⟨hki, hpe⟩ := mem_hits.mp hk
    have hkj : k ≠ j := by
      rintro rfl
      exact hNot hk
    refine mem_hits.mpr ⟨hki, ?_⟩
    exact Classical.byContradiction fun hp => h ⟨k, hki, hkj, hp, hpe⟩
  rw [eq_of_subset_of_card_le sub (cards i).le] at hNot
  exact hNot hOld

omit [Fintype ι] [DecidableEq ι] in
theorem loss_ne_gain (hd : ∀ i j, d i j = d j i) (pd : P (d i j)) (nd : ¬ P (d k l)) :
    s(i, j) ≠ s(k, l) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nd pd
  · exact nd (by rw [hd]; exact pd)

theorem card_four {a b c f : β} [DecidableEq β]
    (ab : a ≠ b) (ac : a ≠ c) (af : a ≠ f) (bc : b ≠ c) (bf : b ≠ f) (cf : c ≠ f) :
    ({a, b, c, f} : Finset β).card = 4 := by
  rw [card_insert_of_notMem (by simp [ab, ac, af]),
      card_insert_of_notMem (by simp [bc, bf]), card_pair cf]

/-- One binary test with matching row counts suffices. Follow an old edge to two
new edges at its endpoints, then to a second old edge. The four are distinct. -/
theorem four_of_test (hd : ∀ i j, d i j = d j i) (he : ∀ i j, e i j = e j i)
    (cards : ∀ i, (hits d P i).card = (hits e P i).card)
    (hij : i ≠ j) (pd : P (d i j)) (pe : ¬ P (e i j)) : 4 ≤ (changes d e).card := by
  obtain ⟨k, ki, kj, ndik, peik⟩ := gain cards hij pd pe
  obtain ⟨l, lj, _, ndjl, pejl⟩ :=
    gain cards hij.symm (by rwa [hd j i]) (by rwa [he j i])
  obtain ⟨p, pk, _, nekp, pdkp⟩ :=
    gain (fun t => (cards t).symm) ki (by rwa [he k i]) (by rwa [hd k i])
  have c₁ := mem_changes (d := d) (e := e) hij (fun h => pe (h ▸ pd))
  have c₂ := mem_changes (d := d) (e := e) ki.symm (fun h => ndik (h.symm ▸ peik))
  have c₃ := mem_changes (d := d) (e := e) lj.symm (fun h => ndjl (h.symm ▸ pejl))
  have c₄ := mem_changes (d := d) (e := e) pk.symm (fun h => nekp (h ▸ pdkp))
  calc
    4 = ({s(i,j), s(i,k), s(j,l), s(k,p)} : Finset (Sym2 ι)).card := by
      exact (card_four (loss_ne_gain hd pd ndik) (loss_ne_gain hd pd ndjl)
        (by simp [ki.symm, kj.symm]) (by simp [hij, kj])
        (loss_ne_gain hd pdkp ndik).symm (loss_ne_gain hd pdkp ndjl).symm).symm
    _ ≤ _ := card_le_card (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨c₁, c₂, c₃, c₄⟩)

/-- Universal lower bound for fixed labels with equal row multisets. -/
theorem four_changes (hd : ∀ i j, d i j = d j i) (he : ∀ i j, e i j = e j i)
    (h : ∀ i, profile d i = profile e i) (hij : i ≠ j) (hne : d i j ≠ e i j) :
    4 ≤ (changes d e).card :=
  four_of_test hd he (hits_eq_of_profiles h (fun x => d i j = x)) hij rfl hne

/-- Local distance distribution at a closed threshold, with the self term omitted. -/
noncomputable def H [LE α] (d : ι → ι → α) (i : ι) (t : α) : ℕ :=
  (hits d (fun x => x ≤ t) i).card

theorem H_eq_of_profiles [LE α] (h : ∀ i, profile d i = profile e i) (i : ι) (t : α) :
    H d i t = H e i t :=
  hits_eq_of_profiles h (fun x => x ≤ t) i

theorem four_changes_of_H [LinearOrder α] (hd : ∀ i j, d i j = d j i)
    (he : ∀ i j, e i j = e j i) (h : ∀ i t, H d i t = H e i t)
    (hij : i ≠ j) (hne : d i j ≠ e i j) : 4 ≤ (changes d e).card := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact four_of_test (P := fun x => x ≤ d i j) hd he (fun a => h a _) hij le_rfl hlt.not_ge
  · rw [changes_comm]
    exact four_of_test (P := fun x => x ≤ e i j) he hd (fun a => (h a _).symm) hij le_rfl hgt.not_ge

variable {X Y : ι → β}

omit [DecidableEq ι] in
theorem mem_moved : i ∈ moved X Y ↔ X i ≠ Y i := by
  simp [moved]

omit [DecidableEq ι] in
theorem moved_pair (hij : i ≠ j) (hi : X i ≠ Y i) (hj : X j ≠ Y j) :
    2 ≤ (moved X Y).card := by
  calc
    2 = ({i, j} : Finset ι).card := (card_pair hij).symm
    _ ≤ _ := card_le_card (by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_moved.mpr hi, mem_moved.mpr hj⟩)

/-- The only property of a shared frame needed is that a pair of fixed labels
has unchanged value. This holds for any common two-point function. -/
theorem two_moved_of_test (hd : ∀ i j, d i j = d j i) (he : ∀ i j, e i j = e j i)
    (cards : ∀ i, (hits d P i).card = (hits e P i).card)
    (fixed : ∀ a b, X a = Y a → X b = Y b → d a b = e a b)
    (hij : i ≠ j) (pd : P (d i j)) (pe : ¬ P (e i j)) : 2 ≤ (moved X Y).card := by
  by_cases hi : X i = Y i
  · obtain ⟨k, _, kj, ndik, peik⟩ := gain cards hij pd pe
    exact moved_pair kj (fun hk => ndik ((fixed i k hi hk).symm ▸ peik))
      (fun hj => pe (fixed i j hi hj ▸ pd))
  by_cases hj : X j = Y j
  · obtain ⟨l, _, li, ndjl, pejl⟩ :=
      gain cards hij.symm (by rwa [hd j i]) (by rwa [he j i])
    exact moved_pair li (fun hl => ndjl ((fixed j l hj hl).symm ▸ pejl)) hi
  exact moved_pair hij hi hj

theorem two_moved (hd : ∀ i j, d i j = d j i) (he : ∀ i j, e i j = e j i)
    (h : ∀ i, profile d i = profile e i)
    (fixed : ∀ a b, X a = Y a → X b = Y b → d a b = e a b)
    (hij : i ≠ j) (hne : d i j ≠ e i j) : 2 ≤ (moved X Y).card :=
  two_moved_of_test hd he (hits_eq_of_profiles h (fun x => d i j = x)) fixed hij rfl hne

theorem two_moved_of_H [LinearOrder α] (hd : ∀ i j, d i j = d j i)
    (he : ∀ i j, e i j = e j i) (h : ∀ i t, H d i t = H e i t)
    (fixed : ∀ a b, X a = Y a → X b = Y b → d a b = e a b)
    (hij : i ≠ j) (hne : d i j ≠ e i j) : 2 ≤ (moved X Y).card := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact two_moved_of_test (P := fun x => x ≤ d i j) hd he (fun a => h a _) fixed
      hij le_rfl hlt.not_ge
  · exact two_moved_of_test (P := fun x => x ≤ e i j) he hd (fun a => (h a _).symm)
      (fun a b ha hb => (fixed a b ha hb).symm) hij le_rfl hgt.not_ge

/-- Distances induced by positions in a fixed ambient space. -/
def pull (δ : β → β → α) (X : ι → β) (a b : ι) : α := δ (X a) (X b)

theorem two_moved_realizations (δ : β → β → α) (hs : ∀ a b, δ a b = δ b a)
    (h : ∀ a, profile (pull δ X) a = profile (pull δ Y) a)
    (hij : i ≠ j) (hne : δ (X i) (X j) ≠ δ (Y i) (Y j)) : 2 ≤ (moved X Y).card :=
  two_moved (X := X) (Y := Y) (fun a b => hs _ _) (fun a b => hs _ _) h
    (fun a b ha hb => by simp only [ha, hb]) hij hne

/-- A transposition away from the diagonal preserves a row multiset. -/
theorem profile_swap (hij : i ≠ j) (hik : i ≠ k)
    (hj : d i j = e i k) (hk : d i k = e i j)
    (h : ∀ x, x ≠ i → x ≠ j → x ≠ k → d i x = e i x) :
    profile d i = profile e i := by
  have map_eq : (univ.erase i).map (Equiv.swap j k).toEmbedding = univ.erase i := by
    rw [map_erase, map_univ_equiv]
    simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  unfold profile
  conv => rhs; rw [← map_eq]
  change _ = ((univ.erase i).val.map (Equiv.swap j k)).map (e i)
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x hx
  have xi := (mem_erase.mp (show x ∈ univ.erase i from hx)).1
  by_cases xj : x = j
  · simp [xj, hj]
  by_cases xk : x = k
  · simp [xk, hk]
  simp [Equiv.swap_apply_of_ne_of_ne xj xk, h x xi xj xk]

/-- The four cross pairs between two disjoint two-element sets. -/
def rectangle (a b c f : ι) : Finset (Sym2 ι) :=
  {s(a,c), s(a,f), s(b,c), s(b,f)}

/-- A switch reverses two values on an alternating rectangle. -/
structure Rectangle (d e : ι → ι → α) (a b c f : ι) (u v : α) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  af : a ≠ f
  bc : b ≠ c
  bf : b ≠ f
  cf : c ≠ f
  uv : u ≠ v
  sym_d : ∀ i j, d i j = d j i
  sym_e : ∀ i j, e i j = e j i
  at_ac : d a c = u ∧ e a c = v
  at_af : d a f = v ∧ e a f = u
  at_bc : d b c = v ∧ e b c = u
  at_bf : d b f = u ∧ e b f = v
  other : ∀ i j, i ≠ j → s(i,j) ∉ rectangle a b c f → d i j = e i j

variable {a b c f : ι} {u v : α}

theorem rectangle_profiles (r : Rectangle d e a b c f u v) (i : ι) :
    profile d i = profile e i := by
  by_cases ia : i = a
  · subst i
    apply profile_swap r.ac r.af (r.at_ac.1.trans r.at_af.2.symm)
      (r.at_af.1.trans r.at_ac.2.symm)
    intro x xa xc xf
    apply r.other _ _ xa.symm
    simp [rectangle, r.ab, r.ac, r.af, xc, xf]
  by_cases ib : i = b
  · subst i
    apply profile_swap r.bc r.bf (r.at_bc.1.trans r.at_bf.2.symm)
      (r.at_bf.1.trans r.at_bc.2.symm)
    intro x xb xc xf
    apply r.other _ _ xb.symm
    simp [rectangle, r.ab.symm, r.bc, r.bf, xc, xf]
  by_cases ic : i = c
  · subst i
    apply profile_swap r.ac.symm r.bc.symm
    · rw [r.sym_d c a, r.sym_e c b, r.at_ac.1, r.at_bc.2]
    · rw [r.sym_d c b, r.sym_e c a, r.at_bc.1, r.at_ac.2]
    intro x xc xa xb
    apply r.other _ _ xc.symm
    simp [rectangle, ia, ib, r.cf, xa, xb]
  by_cases hf : i = f
  · subst i
    apply profile_swap r.af.symm r.bf.symm
    · rw [r.sym_d f a, r.sym_e f b, r.at_af.1, r.at_bf.2]
    · rw [r.sym_d f b, r.sym_e f a, r.at_bf.1, r.at_af.2]
    intro x xf xa xb
    apply r.other _ _ xf.symm
    simp [rectangle, ia, ib, ic, xa, xb]
  apply Multiset.map_congr rfl
  intro x hx
  have xi := (mem_erase.mp (show x ∈ univ.erase i from hx)).1
  apply r.other _ _ xi.symm
  simp [rectangle, ia, ib, ic, hf]

theorem rectangle_changes (r : Rectangle d e a b c f u v) :
    changes d e = rectangle a b c f := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨⟨i, j⟩, h, rfl⟩ := mem_image.mp hp
    obtain ⟨hij, hne⟩ := (mem_filter.mp h).2
    exact Classical.byContradiction fun hout => hne (r.other _ _ hij hout)
  · simp only [rectangle, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_changes r.ac (by rw [r.at_ac.1, r.at_ac.2]; exact r.uv),
      mem_changes r.af (by rw [r.at_af.1, r.at_af.2]; exact r.uv.symm),
      mem_changes r.bc (by rw [r.at_bc.1, r.at_bc.2]; exact r.uv.symm),
      mem_changes r.bf (by rw [r.at_bf.1, r.at_bf.2]; exact r.uv)⟩

theorem rectangle_card (r : Rectangle d e a b c f u v) :
    (changes d e).card = 4 := by
  rw [rectangle_changes r]
  unfold rectangle
  apply card_four <;> simp [r.ab, r.ac, r.af, r.bf, r.cf]

theorem rectangle_moved (r : Rectangle d e a b c f u v)
    (fixed : ∀ i j, X i = Y i → X j = Y j → d i j = e i j)
    (outside : ∀ i, i ≠ c → i ≠ f → X i = Y i) :
    moved X Y = {c, f} := by
  have lower := two_moved r.sym_d r.sym_e (rectangle_profiles r) fixed r.ac
    (by rw [r.at_ac.1, r.at_ac.2]; exact r.uv)
  apply eq_of_subset_of_card_le _ (by rw [card_pair r.cf]; exact lower)
  intro i hi
  by_contra h
  simp only [mem_insert, mem_singleton, not_or] at h
  exact mem_moved.mp hi (outside i h.1 h.2)

end Switch.Profiles
