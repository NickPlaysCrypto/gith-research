import Script
open Finset
namespace GroupCutoff.Strategy.Profile
variable {n : ℕ}

/-- Swap two consecutive positive tests in the history. -/
def cross : ℕ → Profile → Profile
  | 0,node (node a b) (node c d) => node (node a c) (node b d)
  | j+1,node a b => node (cross j a) (cross j b)
  | _,w => w

def turn {α : Type} : ℕ → List α → List α
  | 0,x::y::xs => y::x::xs
  | i+1,x::xs => x::turn i xs
  | _,xs => xs

theorem turn_mem {α : Type} (p : α) (i : ℕ) (ps : List α) :
    p ∈ turn i ps ↔ p ∈ ps := by
  induction i generalizing ps with
  | zero =>
    match ps with
    | [] => simp [turn]
    | [_] => simp [turn]
    | _::_::_ => simp only [turn,List.mem_cons]; tauto
  | succ i ih => cases ps <;> simp [turn,ih]

theorem crossing (i : ℕ) (U : Items n) (ps : List (Items n)) :
    tab U (turn i ps) = cross i (tab U ps) := by
  induction i generalizing U ps with
  | zero =>
    match ps with
    | [] => rfl
    | [p] => rfl
    | p::q::ps =>
      have a : (U \ q) \ p = (U \ p) \ q := by ext; simp; tauto
      have b : (U \ q) ∩ p = (U ∩ p) \ q := by ext; simp; tauto
      have c : (U ∩ q) \ p = (U \ p) ∩ q := by ext; simp; tauto
      have d : U ∩ q ∩ p = U ∩ p ∩ q := by ext; simp; tauto
      simp only [turn,tab,cross,a,b,c,d]
  | succ i ih =>
    cases ps with
    | nil => rfl
    | cons => simp only [turn,tab,cross,ih]

theorem reorder {w : Profile} {d h : ℕ} (i : ℕ) (bad : Bad d h (cross i w)) : Bad d h w := by
  rintro ⟨n,U,ps,rfl,t,ht,ok⟩
  refine bad ⟨n,U,turn i ps,crossing ..,t,ht,?_⟩
  intro A ha
  apply ok
  simpa only [family_iff,turn_mem] using ha

def shuffle : List ℕ → Profile → Profile
  | [],w => w
  | i::xs,w => shuffle xs (cross i w)

theorem reordered {w : Profile} {d h : ℕ} (xs : List ℕ) (bad : Bad d h (shuffle xs w)) :
    Bad d h w := by
  induction xs generalizing w with
  | nil => exact bad
  | cons i xs ih => exact reorder i (ih bad)

end GroupCutoff.Strategy.Profile

namespace GroupCutoff.Strategy.Profile
theorem finalPos {d h : ℕ} {w l r : Profile}
    (a : decide (2^h < populations d w.height w - populations d w.height (diff w r)) = true) :
    Block d h w l r := by
  intro n U q ps e _ hr _ g
  obtain ⟨V,s,rfl⟩ := shrink _ _ hr
  have vu := s.trans inter_subset_left
  apply Nat.not_le.mpr (of_decide_eq_true a)
  rw [← e,Profile.length,← sub vu,Profile.card,Profile.card,← count_hit]
  obtain ⟨t,k,ok⟩ := g
  apply capacity_history
  exact ⟨t,k,fun A ha => ok A (by
    obtain ⟨m,hit⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨m,fun z => hit (disjoint_of_subset_right (s.trans inter_subset_right) z)⟩)⟩
end GroupCutoff.Strategy.Profile
