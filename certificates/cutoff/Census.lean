import Pair
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}

inductive Profile where
  | one : ℕ → Profile
  | node : Profile → Profile → Profile
deriving DecidableEq, Repr
namespace Profile

def tab (U : Items n) : List (Items n) → Profile
  | [] => one U.card
  | p::ps => node (tab (U \ p) ps) (tab (U ∩ p) ps)

def plus : Profile → Profile → Profile
  | one a, one b => one (a+b)
  | node a b, node c d => node (plus a c) (plus b d)
  | _, _ => one 0

theorem add {U V : Items n} (ps : List (Items n)) (dis : Disjoint U V) :
    tab (U ∪ V) ps = plus (tab U ps) (tab V ps) := by
  induction ps generalizing U V with
  | nil => simp [tab,plus,card_union_of_disjoint dis]
  | cons p ps ih =>
    have e : (U ∪ V) \ p = (U \ p) ∪ (V \ p) := by ext; simp; tauto
    have f : (U ∪ V) ∩ p = (U ∩ p) ∪ (V ∩ p) := by ext; simp; tauto
    simp only [tab,e,f,plus]
    rw [ih (dis.mono sdiff_subset sdiff_subset),ih (dis.mono inter_subset_left inter_subset_left)]

theorem join (U p : Items n) (ps : List (Items n)) :
    plus (tab (U \ p) ps) (tab (U ∩ p) ps) = tab U ps := by
  rw [← add ps (show Disjoint (U \ p) (U ∩ p) by
    rw [disjoint_left]; simp; tauto)]
  congr 1
  ext; simp; tauto

def diff : Profile → Profile → Profile
  | one a, one b => one (a-b)
  | node a b, node c d => node (diff a c) (diff b d)
  | _, _ => one 0

def Below : Profile → Profile → Prop
  | one a, one b => a ≤ b
  | node a b, node c d => Below a c ∧ Below b d
  | _, _ => False

theorem mono {V U : Items n} (s : V ⊆ U) (ps : List (Items n)) :
    Below (tab V ps) (tab U ps) := by
  induction ps generalizing U V with
  | nil => exact card_le_card s
  | cons p ps ih =>
    simp only [tab,Below]
    exact ⟨ih (sdiff_subset_sdiff s Subset.rfl),ih (inter_subset_inter s Subset.rfl)⟩

theorem sub {V U : Items n} (s : V ⊆ U) (ps : List (Items n)) :
    tab (U \ V) ps = diff (tab U ps) (tab V ps) := by
  induction ps generalizing U V with
  | nil => simp [tab,diff,card_sdiff_of_subset s]
  | cons p ps ih =>
    have e : (U \ V) \ p = (U \ p) \ (V \ p) := by ext; simp; tauto
    have f : (U \ V) ∩ p = (U ∩ p) \ (V ∩ p) := by ext; simp; tauto
    simp only [tab,e,f,diff]
    rw [ih (sdiff_subset_sdiff s Subset.rfl),ih (inter_subset_inter s Subset.rfl)]

theorem shrink (U : Items n) (ps : List (Items n)) {v : Profile}
    (b : Below v (tab U ps)) : ∃ V ⊆ U, tab V ps = v := by
  induction ps generalizing U v with
  | nil =>
    cases v with
    | node => contradiction
    | one k =>
      obtain ⟨V,s,h⟩ := exists_subset_card_eq (s := U) (n := k) b
      exact ⟨V,s,by simp [tab,h]⟩
  | cons p ps ih =>
    cases v with
    | one => contradiction
    | node a c =>
      simp only [tab,Below] at b
      obtain ⟨A,s,rfl⟩ := ih _ b.1
      obtain ⟨B,t,rfl⟩ := ih _ b.2
      have e : (A ∪ B) \ p = A := by
        ext i
        have a := @s i
        have b := @t i
        simp at a b ⊢; tauto
      have f : (A ∪ B) ∩ p = B := by
        ext i
        have a := @s i
        have b := @t i
        simp at a b ⊢; tauto
      exact ⟨A ∪ B,union_subset (s.trans sdiff_subset) (t.trans inter_subset_left),by rw [tab,e,f]⟩

def height : Profile → ℕ
  | one _ => 0
  | node a _ => a.height+1

theorem length (U : Items n) (ps : List (Items n)) : (tab U ps).height = ps.length := by
  induction ps generalizing U <;> simp_all [tab,height]

def populations (d : ℕ) : ℕ → Profile → ℕ
  | _, one m => bin m d
  | 0, node _ _ => 0
  | h+1, node a b => populations d h (plus a b) - populations d h a

theorem card (U : Items n) (ps : List (Items n)) (d : ℕ) :
    populations d ps.length (tab U ps) = (family U d ps).card := by
  induction ps generalizing U with
  | nil => simp [tab,populations,bin_eq,family]
  | cons p ps ih => rw [List.length_cons,tab,populations,join,ih,ih,count_hit]

def Has (d h : ℕ) (w : Profile) := ∃ n, ∃ U : Items n, ∃ ps, tab U ps = w ∧ feasible U d h ps
def Bad (d h : ℕ) (w : Profile) := ¬ Has d h w

theorem cap {d h : ℕ} {w : Profile} (e : decide (2^h < populations d w.height w) = true) :
    Bad d h w := by
  rintro ⟨n,U,ps,rfl,g⟩
  rw [length, card] at e
  exact not_lt_of_ge (capacity_history g) (of_decide_eq_true e)

theorem plain {d m h : ℕ} : Has d h (one m) ↔ Fits d m h := by
  constructor
  · rintro ⟨n,U,ps,u,s,k,ok⟩
    cases ps with
    | nil =>
      simp only [tab,one.injEq] at u
      exact ⟨n,U,s,u,k,fun A au ad => ok A (mem_powersetCard.mpr ⟨au,ad⟩)⟩
    | cons => simp [tab] at u
  · rintro ⟨n,U,s,e,k,ok⟩
    exact ⟨n,U,[],by rw [tab,e],s,k,fun A m => ok A (mem_powersetCard.mp m).1 (mem_powersetCard.mp m).2⟩
end Profile
end GroupCutoff.Strategy
