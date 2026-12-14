import Exchange

open Finset
namespace GroupCutoff.Strategy.Exchange
variable {n d h : ℕ} {U B A C : Items n} {ps : List (Items n)} {keep : Items n → Bool}

def singles (U B : Items n) (d : ℕ) (ps : List (Items n)) :=
  (family U d (B :: ps)).filter fun X => (X ∩ B).card = 1

def other (keep : Items n → Bool) (U B : Items n) (d : ℕ) (ps : List (Items n)) :=
  (family U d (B :: ps)).filter fun X => keep X = false

/-- Every weak position requires a different extra input on the other side. -/
theorem sibling (near : NearestIn keep U B d ps A C) (gap : 1 < (A \ C).card)
    (loss : ∀ X ∈ singles U B d ps, keep X = false) :
    (singles U B d ps).card + (weak ps A C).card ≤ (other keep U B d ps).card := by
  let S := singles U B d ps
  let F := other keep U B d ps
  have sub : S ⊆ F := fun X x => mem_filter.mpr ⟨(mem_filter.mp x).1,loss X x⟩
  have pick : ∀ a ∈ weak ps A C, ∃ T ∈ F \ S, A \ T = {a} := by
    intro a w
    obtain ⟨T,f,m,b,e⟩ := escape_of_weak near gap w
    exact ⟨T,mem_sdiff.mpr ⟨mem_filter.mpr ⟨f,b⟩,
      fun t => (Nat.ne_of_gt m) (mem_filter.mp t).2⟩,e⟩
  choose! g hg eq using pick
  have bound : (weak ps A C).card ≤ (F \ S).card := by
    apply card_le_card_of_injOn g (fun _ i => hg _ i)
    intro a ha b hb e
    apply singleton_inj.mp
    rw [← eq a ha,← eq b hb,e]
  rw [card_sdiff_of_subset sub] at bound
  have sz := card_le_card sub
  change S.card + (weak ps A C).card ≤ F.card
  omega

/-- A certificate inequality on the exact sibling tree with remaining budget h. -/
theorem cost (near : NearestIn keep U B d ps A C) (gap : 1 < (A \ C).card)
    (loss : ∀ X ∈ singles U B d ps, keep X = false)
    (tree : Strategy n) (ht : tree.height ≤ h)
    (ok : ∀ X ∈ other keep U B d ps, tree.result X = X) :
    2 * ((singles U B d ps).card + (A \ C).card) ≤ ps.toFinset.card + 2 * 2^h := by
  have cap := (family_capacity tree _ ok).trans (Nat.pow_le_pow_right (by decide) ht)
  have left := sibling near gap loss
  have right := charge ps A C
  omega

/-- Exterior sites that can replace a mark without violating a paid positive. -/
def options (U B : Items n) (ps : List (Items n)) (A : Items n) (a : Fin n) : Items n :=
  (U \ (A ∪ B)).filter fun x => ∀ q ∈ ps, A ∩ q = {a} → x ∈ q

theorem option_iff (am : A ∈ family U d (B :: ps)) (two : (A ∩ B).card = 2)
    {a x : Fin n} (ab : a ∈ A ∩ B) (ext : x ∈ U \ (A ∪ B)) :
    x ∈ options U B ps A a ↔ insert x (A.erase a) ∈ singles U B d ps := by
  obtain ⟨au,ac,hits⟩ := (family_iff _ _ _ _).mp am
  obtain ⟨aa,ba⟩ := mem_inter.mp ab
  obtain ⟨xu,xn⟩ := mem_sdiff.mp ext
  obtain ⟨xa,xb⟩ := not_or.mp (mt mem_union.mpr xn)
  let T := insert x (A.erase a)
  have eq : T ∩ B = (A ∩ B).erase a := by
    ext y
    by_cases e : y = x
    · subst y; simp [xb]
    · simp only [T,mem_inter,mem_insert,mem_erase,e,false_or,and_assoc]
  have one : (T ∩ B).card = 1 := by rw [eq,card_erase_of_mem ab,two]
  constructor
  · intro opt
    have tu : T ⊆ U := insert_subset xu (Subset.trans (erase_subset _ _) au)
    have tc : T.card = d := by
      have xo : x ∉ A.erase a := fun m => xa (erase_subset _ _ m)
      have pos := card_pos.mpr (show A.Nonempty from ⟨a,aa⟩)
      rw [show T = insert x (A.erase a) from rfl,card_insert_of_notMem xo,card_erase_of_mem aa]
      omega
    refine mem_filter.mpr ⟨(family_iff _ _ _ _).mpr ⟨tu,tc,?_⟩,one⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | qmem
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T ∩ q).card by omega)
      exact not_disjoint_iff.mpr ⟨z,(mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
    by_contra miss
    have uniq : ∀ y ∈ A ∩ q, y = a := by
      intro y yy
      obtain ⟨ya,yq⟩ := mem_inter.mp yy
      by_contra e
      exact disjoint_left.mp miss (mem_insert_of_mem (mem_erase.mpr ⟨e,ya⟩)) yq
    obtain ⟨y,ya,yq⟩ := not_disjoint_iff.mp (hits q (List.mem_cons_of_mem _ qmem))
    have yy := mem_inter.mpr ⟨ya,yq⟩
    have aq : A ∩ q = {a} := by
      ext z
      rw [mem_singleton]
      exact ⟨uniq z,fun e => by rw [e,← uniq y yy];exact yy⟩
    exact disjoint_left.mp miss (mem_insert_self _ _) ((mem_filter.mp opt).2 q qmem aq)
  · intro tm
    refine mem_filter.mpr ⟨ext,?_⟩
    intro q qmem aq
    have hit := ((family_iff _ _ _ _).mp (mem_filter.mp tm).1).2.2
    obtain ⟨y,yt,yq⟩ := not_disjoint_iff.mp (hit q (List.mem_cons_of_mem _ qmem))
    rcases mem_insert.mp yt with rfl | r
    · exact yq
    obtain ⟨ne,ya⟩ := mem_erase.mp r
    have e := mem_inter.mpr ⟨ya,yq⟩
    rw [aq,mem_singleton] at e
    contradiction

/-- If both marks have an exterior replacement, a positive answer retaining A
cannot eliminate the entire single-mark layer. -/
theorem two_options (am : A ∈ family U d (B :: ps)) (two : (A ∩ B).card = 2)
    {a b : Fin n} (aves : a ∈ A ∩ B) (bves : b ∈ A ∩ B) (ne : a ≠ b)
    (ao : (options U B ps A a).Nonempty) (bo : (options U B ps A b).Nonempty)
    (Q : Items n) (lost : ∀ X ∈ singles U B d ps, Disjoint X Q) : Disjoint A Q := by
  obtain ⟨x,hx⟩ := ao
  obtain ⟨y,hy⟩ := bo
  have p := lost _ ((option_iff am two aves (mem_filter.mp hx).1).mp hx)
  have q := lost _ ((option_iff am two bves (mem_filter.mp hy).1).mp hy)
  apply disjoint_left.mpr
  intro z za zq
  by_cases e : z = a
  · exact disjoint_left.mp q (mem_insert_of_mem (mem_erase.mpr ⟨by subst z; exact ne,za⟩)) zq
  · exact disjoint_left.mp p (mem_insert_of_mem (mem_erase.mpr ⟨e,za⟩)) zq

/-- A negative continuation must query every feasible exterior replacement. -/
theorem negative (am : A ∈ family U d (B :: ps)) (two : (A ∩ B).card = 2)
    {a : Fin n} (ha : a ∈ A ∩ B) (Q : Items n) (miss : Disjoint A Q)
    (lost : ∀ X ∈ singles U B d ps, ¬ Disjoint X Q) : options U B ps A a ⊆ Q := by
  intro x hx
  have p := lost _ ((option_iff am two ha (mem_filter.mp hx).1).mp hx)
  obtain ⟨y,yt,yq⟩ := not_disjoint_iff.mp p
  rcases mem_insert.mp yt with rfl | r
  · exact yq
  exact False.elim (disjoint_left.mp miss (erase_subset _ _ r) yq)
end GroupCutoff.Strategy.Exchange
