import History
open Finset
namespace GroupCutoff.Strategy
variable {n : ℕ}
abbrev Counts := ℕ → ℕ

def mask (i : Fin n) : List (Items n) → ℕ
  | [] => 0
  | p::ps => 2 * mask i ps + if i ∈ p then 1 else 0

def cells (U : Items n) (ps : List (Items n)) : Counts :=
  fun k => (U.filter fun i => mask i ps = k).card

def mergeCounts (w : Counts) : Counts := fun k => w (2*k) + w (2*k+1)
def avoidCounts (w : Counts) : Counts := fun k => w (2*k)
def takeCounts (w : Counts) : Counts := fun k => w (2*k+1)

theorem avoid_cells (U p : Items n) (ps : List (Items n)) :
    avoidCounts (cells U (p::ps)) = cells (U \ p) ps := by
  funext k
  unfold avoidCounts cells
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_sdiff,mask]
  grind

theorem take_cells (U p : Items n) (ps : List (Items n)) :
    takeCounts (cells U (p::ps)) = cells (U ∩ p) ps := by
  funext k
  unfold takeCounts cells
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_inter,mask]
  grind

theorem merge_cells (U p : Items n) (ps : List (Items n)) :
    mergeCounts (cells U (p::ps)) = cells U ps := by
  funext k
  change avoidCounts (cells U (p::ps)) k + takeCounts (cells U (p::ps)) k = _
  rw [avoid_cells,take_cells]
  have h := card_filter_add_card_filter_not (s := U.filter fun i => mask i ps = k) (fun i => i ∈ p)
  have a : ((U.filter fun i => mask i ps = k).filter fun i => i ∈ p) =
      ((U ∩ p).filter fun i => mask i ps = k) := by ext; simp; tauto
  have b : ((U.filter fun i => mask i ps = k).filter fun i => i ∉ p) =
      ((U \ p).filter fun i => mask i ps = k) := by ext; simp; tauto
  rw [a,b,add_comm] at h
  exact h

/-- Recursive inclusion-exclusion using only the multiplicity of each
membership mask. The most recent positive pool is the low bit. -/
def charge (h s : ℕ) := if 1 < s then h-1 else h

theorem fixed_member {U S : Items n} {d h : ℕ} {ps : List (Items n)}
    (f : feasible U d h ps) (su : S ⊆ U) (pos : 0 < S.card)
    (same : ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ ps, x ∈ p ↔ y ∈ p) :
    ∃ x ∈ S, ∃ t : Strategy n, t.height ≤ charge h S.card ∧
      ∀ A ∈ family U d ps, x ∈ A → t.result A = A := by
  obtain ⟨s,hs,ok⟩ := f
  unfold charge
  split
  · rename_i two
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    obtain ⟨t,ht,good⟩ := save s _ x y ne (history_twins d (su hx) (su hy) ne (same x hx y hy)) ok
    exact ⟨x,hx,t,by omega,good⟩
  · obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,hx,s,hs,fun A ha _ => ok A ha⟩

def bin (m d : ℕ) : ℕ := if d ≤ m then m.factorial / (d.factorial * (m-d).factorial) else 0

theorem bin_eq (m d : ℕ) : bin m d = m.choose d := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm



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

end Profile
end GroupCutoff.Strategy

open Finset
namespace GroupCutoff.Strategy.Profile
variable {n : ℕ}

def atMask : Profile → ℕ → ℕ
  | one m, k => if k = 0 then m else 0
  | node a b, k => if k%2 = 0 then atMask a (k/2) else atMask b (k/2)

theorem atMask_eq (U : Items n) (ps : List (Items n)) (k : ℕ) :
    atMask (tab U ps) k = cells U ps k := by
  induction ps generalizing U k with
  | nil => by_cases z : k = 0 <;> simp [tab,atMask,cells,mask,z,Ne.symm]
  | cons p ps ih =>
    rw [tab,atMask]
    split
    · rw [ih,← avoid_cells]
      unfold avoidCounts
      congr 1; omega
    · rw [ih,← take_cells]
      unfold takeCounts
      congr 1; omega

theorem common {x y : Fin n} {ps : List (Items n)} (eq : mask x ps = mask y ps) :
    ∀ p ∈ ps, x ∈ p ↔ y ∈ p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [mask] at eq
    simp only [List.forall_mem_cons]
    split_ifs at eq <;> first | omega | exact ⟨by simp_all,ih (by omega)⟩

def project : Profile → ℕ → Profile
  | one m, _ => one m
  | node a b, i => if i%2 = 0 then node (project a (i/2)) (project b (i/2))
                   else plus (project a (i/2)) (project b (i/2))

theorem project_eq (U : Items n) (ps : List (Items n)) (x : Fin n) :
    tab U (ps.filter fun p => x ∉ p) = project (tab U ps) (mask x ps) := by
  induction ps generalizing U with
  | nil => rfl
  | cons p ps ih =>
    by_cases hx : x ∈ p
    · have e : (2 * mask x ps + 1) / 2 = mask x ps := by omega
      have f : (2 * mask x ps + 1) % 2 ≠ 0 := by omega
      simp only [List.filter_cons,hx,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,mask,if_true,tab,project,e,f]
      rw [← ih,← ih,join]
    · have e : 2 * mask x ps / 2 = mask x ps := by omega
      have f : 2 * mask x ps % 2 = 0 := by omega
      simp only [List.filter_cons,hx,not_false_eq_true,decide_true,if_true,mask,if_false,
        Nat.add_zero,tab,project,e,f,ih]

def removeFirst : Profile → Profile
  | one m => one (m-1)
  | node a b => node (removeFirst a) b

theorem removeFirst_eq {U : Items n} {x : Fin n} (hx : x ∈ U) (ps : List (Items n))
    (out : ∀ p ∈ ps, x ∉ p) :
    tab (U.erase x) ps = removeFirst (tab U ps) := by
  induction ps generalizing U with
  | nil => simp [tab,removeFirst,card_erase_of_mem hx]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at out
    have e : U.erase x \ p = (U \ p).erase x := by ext; simp; tauto
    have f : U.erase x ∩ p = U ∩ p := by
      ext y
      by_cases h : y = x
      · simp [h,out.1]
      · simp [h]
    rw [tab,e,f,tab,removeFirst,ih (mem_sdiff.mpr ⟨hx,out.1⟩) out.2]

theorem disclose {d h : ℕ} {w : Profile} (i : ℕ)
    (valid : decide (0 < d ∧ 0 < atMask w i) = true)
    (child : Bad (d-1) (charge h (atMask w i)) (removeFirst (project w i))) :
    Bad d h w := by
  rintro ⟨n,U,ps,rfl,f⟩
  rw [atMask_eq] at valid child
  obtain ⟨hd,hp⟩ := of_decide_eq_true valid
  let S := U.filter fun x => mask x ps = i
  obtain ⟨x,hx,t,ht,ok⟩ := fixed_member (S := S) f (filter_subset ..) hp (by
    intro a ha b hb
    exact common ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  obtain ⟨xu,xe⟩ := mem_filter.mp hx
  refine child ⟨n,U.erase x,ps.filter fun p => x ∉ p,?_,fixOne x t,(fixOne_height ..).trans ht,?_⟩
  · rw [removeFirst_eq xu _ (by intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2),
      project_eq,xe]
  · intro A m
    obtain ⟨au,ac,hits⟩ := (family_iff ..).mp m
    have ax : x ∉ A := fun h => (mem_erase.mp (au h)).1 rfl
    have b : insert x A ∈ family U d ps := by
      apply (family_iff ..).mpr
      refine ⟨insert_subset xu (au.trans (erase_subset ..)), by rw [card_insert_of_notMem ax]; omega,?_⟩
      intro p hp dis
      obtain ⟨xp,dj⟩ := disjoint_insert_left.mp dis
      exact hits p (List.mem_filter.mpr ⟨hp,by simpa using xp⟩) dj
    rw [fixOne_spec,ok _ b (mem_insert_self ..),erase_insert ax]
end GroupCutoff.Strategy.Profile

open Finset
namespace GroupCutoff.Strategy.Profile
variable {n : ℕ}

def zeros : Profile → Profile
  | one _ => one 0
  | node a b => node a.zeros b.zeros

theorem zero_le (w : Profile) : Below w.zeros w := by
  induction w <;> simp_all [zeros,Below]

theorem zero_tab (U : Items n) (ps : List (Items n)) : (tab U ps).zeros = tab ∅ ps := by
  induction ps generalizing U <;> simp_all [tab,zeros]

def put : Profile → ℕ → ℕ → Profile
  | one m, i, k => if i = 0 then one k else one m
  | node a b, i, k => if i%2 = 0 then node (put a (i/2) k) b else node a (put b (i/2) k)

theorem put_le {v w : Profile} (b : Below v w) (i k : ℕ)
    (e : k ≤ atMask w i) : Below (put v i k) w := by
  induction v generalizing w i with
  | one m =>
    cases w <;> simp_all [put,Below,atMask]
    split <;> subst_vars <;> simp_all [Below]
  | node l r hl hr =>
    cases w with
    | one => contradiction
    | node a c =>
      simp only [Below] at b
      rw [put]
      rw [atMask] at e
      split
      · rename_i f
        exact And.intro (hl b.1 _ (by rwa [if_pos f] at e)) b.2
      · rename_i f
        exact And.intro b.1 (hr b.2 _ (by rwa [if_neg f] at e))

theorem split_mask (U q : Items n) (ps : List (Items n)) (i : ℕ) :
    atMask (tab (U \ q) ps) i + atMask (tab (U ∩ q) ps) i = atMask (tab U ps) i := by
  simp only [atMask_eq]
  rw [← avoid_cells,← take_cells]
  exact congrFun (merge_cells U q ps) i

def Block (d h : ℕ) (w left right : Profile) : Prop :=
  ∀ {n} (U q : Items n) (ps : List (Items n)), tab U ps = w →
    Below left (tab (U \ q) ps) → Below right (tab (U ∩ q) ps) →
    feasible (U \ q) d h ps → feasible U d h (q::ps) → False

variable {d h : ℕ} {w l r : Profile}
theorem neg (bad : Bad d h l) : Block d h w l r := by
  intro n U q ps _ hl _ a _
  obtain ⟨V,s,e⟩ := shrink _ _ hl
  obtain ⟨t,k,ok⟩ := a
  refine bad ⟨n,V,ps,e,t,k,?_⟩
  intro A ha
  obtain ⟨u,c,hits⟩ := (family_iff ..).mp ha
  exact ok _ ((family_iff ..).mpr ⟨u.trans s,c,hits⟩)

theorem pos (bad : Bad d h (node (diff w r) r)) : Block d h w l r := by
  intro n U q ps e _ hr _ a
  obtain ⟨V,s,rfl⟩ := shrink _ _ hr
  obtain ⟨t,k,ok⟩ := a
  refine bad ⟨n,U,V::ps,?_,t,k,?_⟩
  · have subV := s.trans inter_subset_left
    rw [tab,sub subV,inter_eq_right.mpr subV,e]
  · intro A ha
    obtain ⟨ha,hit⟩ := mem_filter.mp ha
    exact ok _ (mem_filter.mpr ⟨ha,fun z => hit (disjoint_of_subset_right (s.trans inter_subset_right) z)⟩)

theorem cut (i k : ℕ) (a : Block d h w (put l i (atMask w i+1-k)) r)
    (b : Block d h w l (put r i k)) : Block d h w l r := by
  intro n U q ps e hl hr no yes
  by_cases ge : k ≤ atMask (tab (U ∩ q) ps) i
  · exact b U q ps e hl (put_le hr i k ge) no yes
  · have z := split_mask U q ps i
    rw [e] at z
    exact a U q ps e (put_le hl i _ (by omega)) hr no yes

theorem ruledOut (t : Block d h w w.zeros w.zeros) : Bad d (h+1) w := by
  rintro ⟨n,U,ps,rfl,f⟩
  obtain ⟨q,a,b⟩ := branch_history f
  rw [zero_tab] at t
  exact t U q ps rfl (mono (empty_subset _) _) (mono (empty_subset _) _) a b
end GroupCutoff.Strategy.Profile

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
