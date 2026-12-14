import Width
open Finset
namespace GroupCutoff.Strategy.Global
variable {n h : ℕ} {U B Q : Items n}

theorem two_triples_gap (i j k : ℕ) (small : i ≤ 3) (pair : j ≤ 3) (extra : k ≤ 5) :
    let v := (i+j+k).choose 3 - (j+k).choose 3 - ((i+k).choose 3 - k.choose 3)
    v ≤ 30 ∨ 33 ≤ v := by
  have tab : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 6,
      let v := (a.val+b.val+c.val).choose 3 - (b.val+c.val).choose 3 -
        ((a.val+c.val).choose 3 - c.val.choose 3)
      v ≤ 30 ∨ 33 ≤ v := by decide +kernel
  exact tab ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩

theorem paired_gap {V : Items n} (b : B.card ≤ 3) (q : (V ∩ Q).card ≤ 3)
    (off : Disjoint (V ∩ Q) B) (few : ((V \ Q) \ B).card ≤ 5) :
    (family V 3 [Q,B]).card ≤ 30 ∨ 33 ≤ (family V 3 [Q,B]).card := by
  let i := (V ∩ B).card
  let j := (V ∩ Q).card
  let k := ((V \ Q) \ B).card
  have z : (V \ B) ∩ Q = V ∩ Q := by
    ext x
    constructor
    · intro m
      obtain ⟨p,r⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨(mem_sdiff.mp p).1,r⟩
    · intro m
      obtain ⟨p,r⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨p,disjoint_left.mp off m⟩,r⟩
  have w : (V \ B) \ Q = (V \ Q) \ B := by
    ext x; simp [and_comm,and_left_comm]
  have e : (V \ B).card = j+k := by
    have l := card_inter_add_card_sdiff (V \ B) Q
    rw [z,w] at l
    exact l.symm
  have uv : i+(V \ B).card = V.card := card_inter_add_card_sdiff V B
  have vq : j+(V \ Q).card = V.card := card_inter_add_card_sdiff V Q
  have big : V.card = i+j+k := by omega
  have other : (V \ Q).card = i+k := by omega
  have g := two_triples_gap i j k ((card_le_card inter_subset_right).trans b) q few
  rw [count_hit,count_hit,count_hit,family,family,family,family,
    card_powersetCard,card_powersetCard,card_powersetCard,card_powersetCard,big,e,other]
  exact g

theorem triple_three (size : U.card = 11) (bu : B ⊆ U) (tr : B.card = 3)
    (sol : feasible U 3 7 [B]) : False := by
  obtain ⟨P,no,yes⟩ := branch_history (h := 6) sol
  have big := first_large (d := 3) size bu tr (by decide) (two_row n) no yes (by decide)
  have u := card_inter_add_card_sdiff U P
  have v := card_inter_add_card_sdiff U B
  rw [inter_eq_right.mpr bu,tr] at v
  have w := card_inter_add_card_sdiff (U \ P) B
  have m := capacity_history yes
  rw [count_hit,count_hit,count_hit,family,family,family,family,
    card_powersetCard,card_powersetCard,card_powersetCard,card_powersetCard,
    size,show (U \ B).card = 8 by omega,show (11:ℕ).choose 3 = 165 by decide,
    show (8:ℕ).choose 3 = 56 by decide] at m
  have eight : (U \ P).card = 8 := by
    by_contra ne
    have l := Nat.choose_le_choose 3 (show (U \ P).card ≤ 7 by omega)
    rw [show (7:ℕ).choose 3 = 35 by decide] at l
    omega
  rw [eight,show (8:ℕ).choose 3 = 56 by decide] at m
  have few : ((U \ P) \ B).card ≤ 5 := by
    by_contra! gt
    have l := Nat.choose_le_choose 3 (show 6 ≤ ((U \ P) \ B).card by omega)
    rw [show (6:ℕ).choose 3 = 20 by decide] at l
    omega
  have le := card_le_card (show (U \ P) ∩ B ⊆ B from inter_subset_right)
  have eq := eq_of_subset_of_card_le (show (U \ P) ∩ B ⊆ B from inter_subset_right)
    (show B.card ≤ ((U \ P) ∩ B).card by omega)
  have off : Disjoint (U ∩ P) B := by
    rw [← eq]
    exact disjoint_left.mpr fun i ip m =>
      (mem_sdiff.mp (mem_inter.mp m).1).2 (mem_inter.mp ip).2
  have pop : (family U 3 [P,B]).card = 63 := by
    rw [count_hit,count_hit,count_hit,family,family,family,family,
      card_powersetCard,card_powersetCard,card_powersetCard,card_powersetCard,
      size,show (U \ B).card = 8 by omega,eight,show ((U \ P) \ B).card = 5 by omega]
    decide
  obtain ⟨R,l,r⟩ := branch_history (h := 5) yes
  have sub : (U \ R) ∩ P ⊆ U ∩ P := inter_subset_inter sdiff_subset (Subset.refl _)
  have cut : ((U \ R) \ P) \ B ⊆ (U \ P) \ B :=
    sdiff_subset_sdiff (sdiff_subset_sdiff sdiff_subset (Subset.refl _)) (Subset.refl _)
  have gap := paired_gap (V := U \ R) tr.le (Q := P)
    ((card_le_card sub).trans (by omega)) (Disjoint.mono_left sub off)
    ((card_le_card cut).trans few)
  have lt := capacity_history l
  have rt := capacity_history r
  rw [count_hit,pop] at rt
  omega

theorem three_nine (sol : Fits 3 9 7) : False := by
  rcases branches (h := 6) sol (by decide) (by decide) with same | ⟨a,_⟩ | ⟨_,b⟩
  · exact (by decide : ¬ (9:ℕ).choose 3 ≤ 2^6) (capacity same)
  · rcases branches (h := 5) a (by decide) (by decide) with same | ⟨c,_⟩ | ⟨_,c⟩
    · exact (by decide : ¬ (8:ℕ).choose 3 ≤ 2^5) (capacity same)
    · exact (by decide : ¬ (7:ℕ).choose 3 ≤ 2^5) (capacity c)
    · exact (by decide : ¬ (7:ℕ).choose 2 ≤ 2^4) (capacity c)
  · obtain ⟨m,V,s,v,k,ok⟩ := b
    have he := two_row m V v 5 ⟨s,k,fun X m =>
      ok X (mem_powersetCard.mp m).1 (mem_powersetCard.mp m).2⟩
    omega

theorem three_row (n : ℕ) : row n 3 := by
  intro U sz h sol
  by_contra! lt
  obtain ⟨s,b,ok⟩ := sol
  obtain ⟨Q,no,yes⟩ := branch_history (U := U) (d := 3) (ps := []) (h := 7) ⟨s,by omega,ok⟩
  by_cases small : (U ∩ Q).card ≤ 2
  · have e := card_inter_add_card_sdiff U Q
    obtain ⟨V,vu,vc⟩ := exists_subset_card_eq (show 9 ≤ (U \ Q).card by omega)
    obtain ⟨t,k,o⟩ := no
    exact three_nine ⟨n,V,t,vc,k,fun X xv xd => o X (mem_powersetCard.mpr ⟨xv.trans vu,xd⟩)⟩
  obtain ⟨D,du,dc⟩ := exists_subset_card_eq (show 3 ≤ (U ∩ Q).card by omega)
  obtain ⟨t,k,o⟩ := yes
  apply triple_three sz (du.trans inter_subset_left) dc
  refine ⟨t,k,?_⟩
  intro X m
  obtain ⟨xu,xd,hits⟩ := (family_iff ..).mp m
  apply o
  refine (family_iff ..).mpr ⟨xu,xd,?_⟩
  intro p mp
  have eq : p = Q := by simpa using mp
  subst p
  exact fun miss => hits D List.mem_cons_self (Disjoint.mono_right (du.trans inter_subset_right) miss)

end GroupCutoff.Strategy.Global
