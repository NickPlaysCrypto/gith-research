import Census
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
#print axioms disclose
end GroupCutoff.Strategy.Profile
