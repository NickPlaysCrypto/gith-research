import Project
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
#print axioms ruledOut
end GroupCutoff.Strategy.Profile
