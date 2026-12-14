import Box
open Finset
namespace GroupCutoff.Strategy.Reserve.Box
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def allowed : Blocks 11 := blocks ∪ {{0},{1},{3},{4},{6},{7}}

theorem lam : Laminar allowed := by
  unfold Laminar
  decide +kernel

theorem plain : ∀ A ∈ cases3, positive A separate ⊆ allowed := by
  decide +kernel

theorem separate_clean (A : Items 11) (a : A ∈ cases3) : ¬ Pattern (blocks ∪ positive A separate) := by
  have sub : blocks ∪ positive A separate ⊆ allowed := union_subset subset_union_left (plain _ a)
  exact laminar_clean fun E e q b => lam E (sub e) q (sub b)

def X : Items 11 := {0,1,2}
def Y : Items 11 := {3,4,5}

theorem tab : ∀ i : Fin 4, ∀ j : Fin 4, ∀ k : Fin 6,
    let m := (i.val+j.val+k.val).choose 3 + k.val.choose 3 -
             ((i.val+k.val).choose 3 + (j.val+k.val).choose 3)
    m ≤ 30 ∨ 33 ≤ m := by
  decide +kernel

theorem count (U : Items 11) :
    (family U 3 [X,Y]).card =
    U.card.choose 3 + ((U \ X) \ Y).card.choose 3 -
    ((U \ X).card.choose 3 + (U \ Y).card.choose 3) := by
  have a : (family (U \ X) 3 [Y]).card ≤ (family U 3 [Y]).card := by
    apply card_le_card
    intro A ha
    rw [family_iff] at ha ⊢
    exact ⟨ha.1.trans sdiff_subset,ha.2⟩
  have b := card_le_card (show (U \ Y).powersetCard 3 ⊆ U.powersetCard 3 from
    fun A h => mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans sdiff_subset,(mem_powersetCard.mp h).2⟩)
  have c := card_le_card (show ((U \ X) \ Y).powersetCard 3 ⊆ (U \ X).powersetCard 3 from
    fun A h => mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans sdiff_subset,(mem_powersetCard.mp h).2⟩)
  simp only [count_hit,show ∀ V : Items 11, family V 3 [] = V.powersetCard 3 from fun _ => rfl,
    card_powersetCard] at a b c ⊢
  omega

theorem all_splits (q : Items 11) :
    let m := (before.filter fun A => Disjoint A q).card
    m ≤ 30 ∨ 33 ≤ m := by
  let U := (univ : Items 11) \ q
  have e : (before.filter fun A => Disjoint A q) = family U 3 [X,Y] := absent _ _ _ _
  simp only [e,count]
  have xy : Disjoint X Y := by decide
  have i := card_le_card (show U ∩ X ⊆ X from inter_subset_right)
  have j := card_le_card (show U ∩ Y ⊆ Y from inter_subset_right)
  have k := card_le_card (show (U \ X) \ Y ⊆ ((univ : Items 11) \ X) \ Y from
    sdiff_subset_sdiff (sdiff_subset_sdiff (subset_univ U) (Subset.refl X)) (Subset.refl Y))
  rw [show X.card = 3 by decide] at i
  rw [show Y.card = 3 by decide] at j
  rw [show (((univ : Items 11) \ X) \ Y).card = 5 by decide] at k
  have a := card_sdiff_add_card_inter U X
  have b := card_sdiff_add_card_inter U Y
  have c := card_sdiff_add_card_inter (U \ X) Y
  have eq : (U \ X) ∩ Y = U ∩ Y := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,fun h => disjoint_left.mp xy h m.2⟩,m.2⟩⟩
  rw [eq] at c
  have ans := tab ⟨_,Nat.lt_succ_of_le i⟩ ⟨_,Nat.lt_succ_of_le j⟩ ⟨_,Nat.lt_succ_of_le k⟩
  dsimp only at ans
  rw [show (U ∩ X).card + (U ∩ Y).card + ((U \ X) \ Y).card = U.card by omega,
      show (U ∩ X).card + ((U \ X) \ Y).card = (U \ Y).card by omega,
      show (U ∩ Y).card + ((U \ X) \ Y).card = (U \ X).card by omega,
      Nat.add_comm (Nat.choose (U \ Y).card 3) (Nat.choose (U \ X).card 3)] at ans
  exact ans

theorem seven (s : Strategy 11) (ok : ∀ A ∈ before, s.result A = A) : 7 ≤ s.height := by
  by_contra! h
  cases s with
  | leaf X =>
    have b := family_capacity (.leaf X) before ok
    rw [size.2.2,height] at b
    omega
  | test q l r =>
    rw [height] at h
    obtain ⟨a,b⟩ := first_pool_capacity q l r before 5 (by omega) (by omega) ok
    have := card_filter_add_card_filter_not (s:=before) fun A => Disjoint A q
    rw [size.2.2] at this
    have c := all_splits q
    dsimp only at c
    have aa : (before.filter fun A => Disjoint A q).card ≤ 2^5 := a
    have bb : (before.filter fun A => ¬ Disjoint A q).card ≤ 2^5 := b
    rcases c with s|s
    · have z : (63:ℕ) ≤ 30 + 2^5 := this ▸ Nat.add_le_add s bb
      exact (by decide : ¬ (63:ℕ) ≤ 30 + 2^5) z
    · exact (by decide : ¬ (33:ℕ) ≤ 2^5) (le_trans s aa)

end GroupCutoff.Strategy.Reserve.Box
