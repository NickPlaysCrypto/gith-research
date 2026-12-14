import Judge
import Prefix
open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u : ℕ} {U : Items u} {ps : List (Items u)}

def sets : ℕ → List ℕ
  | 0 => []
  | r+1 => 7 :: (sets r).map (fun b => b <<< 3)

theorem pick_sites (k : ℕ) (pos : 0 < k) (sz : k ≤ U.card) :
    ∃ f : ℕ → Fin u, Label k f ∧ ∀ i < k, f i ∈ U := by
  obtain ⟨S,sub,e⟩ := exists_subset_card_eq sz
  let a := (Finset.equivFinOfCardEq e).symm
  let f (i : ℕ) := (a ⟨i % k,Nat.mod_lt i pos⟩).val
  refine ⟨f,?_,fun i _ => sub (a ⟨i%k,Nat.mod_lt i pos⟩).property⟩
  intro i hi j hj eq
  have x : (⟨i%k,Nat.mod_lt i pos⟩ : Fin k) = ⟨j%k,Nat.mod_lt j pos⟩ :=
    a.injective (Subtype.ext eq)
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val x

/-- Label each triple consecutively. Only two additional live sites are needed. -/
theorem layout (sep : ps.Pairwise Disjoint) (width : ∀ p ∈ ps, (U ∩ p).card = 3)
    (room : 3*ps.length+2 ≤ U.card) :
    ∃ f : ℕ → Fin u, Label (3*ps.length+2) f ∧
      (∀ i < 3*ps.length+2, f i ∈ U) ∧ ∀ p ∈ ps, ∃ r ∈ sets ps.length,
        ∀ i < 3*ps.length+2, r.testBit i = true → f i ∈ p := by
  induction ps generalizing U with
  | nil =>
    obtain ⟨f,l,s⟩ := pick_sites 2 (by decide) room
    exact ⟨f,l,s,by simp⟩
  | cons p ps ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp width
    have eq (q : Items u) (m : q ∈ ps) : (U \ p) ∩ q = U ∩ q := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,disjoint_right.mp (avoid q m) a.2⟩,a.2⟩⟩
    rw [List.length_cons] at room ⊢
    have sz := card_inter_add_card_sdiff U p
    obtain ⟨a,la,sa⟩ := pick_sites 3 (by decide) first.ge
    obtain ⟨b,lb,sb,cover⟩ := ih (U := U \ p) tail
      (fun q h => (congrArg Finset.card (eq q h)).trans (rest q h)) (by omega)
    let f (i : ℕ) := if i < 3 then a i else b (i-3)
    refine ⟨f,?_,?_,?_⟩
    · intro i hi j hj e
      unfold f at e
      split at e <;> split at e
      · exact la _ (by omega) _ (by omega) e
      · have m := (mem_inter.mp (sa i (by omega))).2
        exact False.elim ((mem_sdiff.mp (sb (j-3) (by omega))).2 (e ▸ m))
      · have m := (mem_inter.mp (sa j (by omega))).2
        exact False.elim ((mem_sdiff.mp (sb (i-3) (by omega))).2 (e.symm ▸ m))
      · have := lb _ (by omega) _ (by omega) e
        omega
    · intro i hi
      unfold f
      split
      · exact (mem_inter.mp (sa _ (by omega))).1
      · exact (mem_sdiff.mp (sb _ (by omega))).1
    · intro q mq
      rw [sets]
      rcases List.mem_cons.mp mq with rfl|m
      · refine ⟨7,List.mem_cons_self ..,?_⟩
        intro i _ t
        have lt : i < 3 := by
          by_contra! x
          have z : (7:ℕ) < 2^i := lt_of_lt_of_le (by decide : (7:ℕ) < 2^3)
            (Nat.pow_le_pow_right (by decide) x)
          rw [Nat.testBit_lt_two_pow z] at t; contradiction
        rw [show f i = a i from if_pos lt]
        exact (mem_inter.mp (sa i lt)).2
      · obtain ⟨r,mr,hit⟩ := cover q m
        refine ⟨r <<< 3,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,mr,rfl⟩),?_⟩
        intro i hi k
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at k
        rw [show f i = b (i-3) from if_neg (by omega)]
        exact hit _ (by omega) k.2

theorem from_layout (core : Bad ⟨20,8,15,sets 6⟩)
    (sep : ps.Pairwise Disjoint) (len : ps.length = 6)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (room : 20 ≤ U.card) :
    ¬ feasible U 8 15 ps := by
  obtain ⟨f,hf,sub,cover⟩ := layout sep width (by omega)
  rw [len] at hf sub cover
  rintro ⟨s,ht,ok⟩
  apply core f hf s ht
  intro X live
  apply ok
  refine (family_iff ..).mpr ⟨?_,?_,?_⟩
  · intro x m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact sub _ (mem_range.mp (live.1 hi))
  · rw [card_image_of_injOn (inj_on hf live.1)]
    exact live.2.1
  · intro p hp
    obtain ⟨r,hr,hit⟩ := cover p hp
    obtain ⟨i,hi,io⟩ := live.2.2 r hr
    exact not_disjoint_iff.mpr ⟨f i,mem_image_of_mem f hi,hit _ (mem_range.mp (live.1 hi)) io⟩

end GroupCutoff.Strategy.Sparse
