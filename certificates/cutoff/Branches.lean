import Saving
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

def OK (U : Items n) (d : ℕ) (s : Strategy n) :=
  ∀ A, A ⊆ U → A.card = d → s.result A = A

def Fits (d m h : ℕ) := ∃ n, ∃ U : Items n, ∃ s : Strategy n,
  U.card = m ∧ s.height ≤ h ∧ OK U d s

theorem capacity {d m h : ℕ} (a : Fits d m h) : m.choose d ≤ 2^h := by
  obtain ⟨_,U,s,rfl,hh,ok⟩ := a
  rw [← card_powersetCard]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  apply family_capacity
  intro A ha
  exact ok _ (mem_powersetCard.mp ha).1 (mem_powersetCard.mp ha).2

theorem depth_pos {d m h : ℕ} (a : Fits d m h) (h₁ : 0 < d) (h₂ : d < m) : 0 < h := by
  have hi := capacity a
  have hp := Nat.choose_pos h₂.le
  by_contra! z
  rw [show h = 0 by omega, pow_zero] at hi
  have := Nat.choose_eq_one_iff.mp (show m.choose d = 1 by omega)
  omega

def Hits (U q : Items n) (d : ℕ) (A : Items n) :=
  A ⊆ U ∧ A.card = d ∧ ¬ Disjoint A q

theorem twin_hits {U q : Items n} {x y : Fin n} (d : ℕ) (xu : x ∈ U) (yu : y ∈ U)
    (xq : x ∈ q) (yq : y ∈ q) (ne : x ≠ y) : Twins (Hits U q d) x y := by
  constructor
  · rintro A ⟨au,ac,aq⟩
    have perm (B : Items n) (xb : x ∈ B) (yb : y ∈ B) : permute (Sw x y) B = B := by
      ext z
      rw [swap_mem, Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all
    refine ⟨?_,by rw [permute,card_map,ac],?_⟩
    · conv => rhs; rw [← perm U xu yu]
      exact map_subset_map.mpr au
    · conv => rhs; rw [← perm q xq yq]
      exact fun h => aq ((disjoint_map (Sw x y).toEmbedding).mp h)
  · rintro A B ⟨au,ac,_⟩ ⟨bu,_,_⟩ ax ay z bz az
    have zy : z ∉ A.erase x := fun a => az (mem_erase.mp a).2
    refine ⟨insert_subset (bu bz) ((erase_subset ..).trans au), ?_, ?_⟩
    · rw [card_insert_of_notMem zy, card_erase_of_mem ax]
      have := card_pos.mpr ⟨x,ax⟩
      omega
    · intro bad
      have xy := Ne.symm ne
      exact disjoint_left.mp bad (mem_insert_of_mem (mem_erase.mpr ⟨xy,ay⟩)) yq

theorem restrict_yes {U : Items n} (s : Strategy n) {x : Fin n} {d h : ℕ} (xu : x ∈ U)
    (hd : 0 < d) (hh : s.height ≤ h)
    (ok : ∀ A, A ⊆ U → A.card = d → x ∈ A → s.result A = A) :
    Fits (d-1) (U.card-1) h := by
  refine ⟨n,U.erase x,fixOne x s,card_erase_of_mem xu,(fixOne_height ..).trans hh,?_⟩
  intro A ha ca
  have ax : x ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
  have ai : insert x A ⊆ U := insert_subset xu (ha.trans (erase_subset ..))
  rw [fixOne_spec, ok _ ai (by rw [card_insert_of_notMem ax]; omega) (mem_insert_self ..),
    erase_insert ax]

theorem branches {d m h : ℕ} (a : Fits d m (h+1)) (hd : 1 < d) (dm : d < m) :
    Fits d m h ∨ (Fits d (m-1) h ∧ Fits (d-1) (m-1) h) ∨
      (0 < h ∧ Fits (d-1) (m-1) (h-1)) := by
  obtain ⟨n,U,s,rfl,hh,ok⟩ := a
  cases s with
  | leaf g => exact Or.inl ⟨n,U,leaf g,rfl,Nat.zero_le _,ok⟩
  | test q l r =>
    simp only [height] at hh
    have hl : l.height ≤ h := by omega
    have hr : r.height ≤ h := by omega
    have yes : ∀ A, Hits U q d A → r.result A = A := by
      rintro A ⟨au,ac,aq⟩
      simpa only [result,if_neg aq] using ok _ au ac
    by_cases empty : Disjoint U q
    · left
      refine ⟨n,U,l,rfl,hl,?_⟩
      intro A au ac
      simpa only [result,if_pos (Disjoint.mono_left au empty)] using ok _ au ac
    obtain ⟨x,xu,xq⟩ := not_disjoint_iff.mp empty
    have pos := restrict_yes r xu (by omega : 0 < d) hr (fun A au ac ax =>
      yes A ⟨au,ac,fun z => disjoint_left.mp z ax xq⟩)
    by_cases two : ∃ y ∈ U, y ∈ q ∧ x ≠ y
    · obtain ⟨y,yu,yq,xy⟩ := two
      obtain ⟨t,ht,good⟩ := save r _ x y xy (twin_hits d xu yu xq yq xy) yes
      refine Or.inr (Or.inr ⟨depth_pos pos (by omega) (by omega),
        restrict_yes t xu (by omega) (by omega) ?_⟩)
      exact fun A au ac ax => good A ⟨au,ac,fun z => disjoint_left.mp z ax xq⟩ ax
    · refine Or.inr (Or.inl ⟨⟨n,U.erase x,l,card_erase_of_mem xu,hl,?_⟩,pos⟩)
      intro A ha ac
      have aq : Disjoint A q := by
        apply disjoint_left.mpr
        intro z az zq
        obtain ⟨zx,zu⟩ := mem_erase.mp (ha az)
        exact two ⟨z,zu,zq,Ne.symm zx⟩
      simpa only [result,if_pos aq] using ok A (ha.trans (erase_subset ..)) ac
end GroupCutoff.Strategy
