import Packing
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d : ℕ} {V U : Items n} {ps : List (Items n)}

def sizesAt (U : Items n) (ps : List (Items n)) :=
  ps.map fun p => (U ∩ p).card

def freeSites (U : Items n) : List (Items n) → Items n
  | [] => U
  | p::rs => freeSites (U \ p) rs

def sieve (d : ℕ) : ℕ → List ℕ → ℕ
  | m,[] => m.choose d
  | m,i::is => sieve d m is - sieve d (m-i) is

theorem live_sizes {p : Items n} (off : ∀ q ∈ ps, Disjoint p q) :
    sizesAt (V \ p) ps = sizesAt V ps := by
  unfold sizesAt
  apply List.map_congr_left
  intro q m
  have eq : (V \ p) ∩ q = V ∩ q := by
    ext i
    constructor
    · intro a
      obtain ⟨ip,iq⟩ := mem_inter.mp a
      exact mem_inter.mpr ⟨(mem_sdiff.mp ip).1,iq⟩
    · intro a
      obtain ⟨iv,iq⟩ := mem_inter.mp a
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨iv,disjoint_right.mp (off q m) iq⟩,iq⟩
  rw [eq]

theorem sieve_card (sep : ps.Pairwise Disjoint) (V : Items n) (d : ℕ) :
    (family V d ps).card = sieve d V.card (sizesAt V ps) ∧
    V.card = (sizesAt V ps).sum + (freeSites V ps).card := by
  induction ps generalizing V with
  | nil => simp [sizesAt,family,sieve,freeSites]
  | cons p ps ih =>
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨a,_⟩ := ih tail V
    obtain ⟨b,c⟩ := ih tail (V \ p)
    rw [live_sizes off] at b c
    have e := card_inter_add_card_sdiff V p
    have u : sizesAt V (p::ps) = (V ∩ p).card :: sizesAt V ps := rfl
    rw [u,List.sum_cons,freeSites,count_hit,a,b,sieve,
      show V.card - (V ∩ p).card = (V \ p).card by omega]
    exact ⟨rfl,by omega⟩

theorem free_mono (vu : V ⊆ U) (ps : List (Items n)) : freeSites V ps ⊆ freeSites U ps := by
  induction ps generalizing V U with
  | nil => exact vu
  | cons p ps ih => exact ih (sdiff_subset_sdiff vu (Subset.refl _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem gap_table :
    ∀ a b c e : Fin 4, ∀ f : Fin 3,
      let s := [a.val,b.val,c.val,e.val]
      let u := sieve 5 (s.sum+f.val) s
      (230 ≤ u → u ≤ 256 → u = 243) ∧ (u ≤ 128 → u ≤ 114) := by
  decide +kernel

theorem gaps (sep : ps.Pairwise Disjoint) (size : U.card = 14)
    (shape : sizesAt U ps = [3,3,3,3]) (vu : V ⊆ U) :
    let m := (family V 5 ps).card
    (230 ≤ m → m ≤ 256 → m = 243) ∧ (m ≤ 128 → m ≤ 114) := by
  have g := (sieve_card sep U 5).2
  rw [size,shape,show ([3,3,3,3] : List ℕ).sum = 12 by decide] at g
  have w := card_le_card (free_mono vu ps)
  obtain ⟨a,b⟩ := sieve_card sep V 5
  have le : ∀ (i : ℕ), i ∈ sizesAt V ps → i ≤ 3 := by
    intro i mi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mi
    have m : (U ∩ p).card ∈ sizesAt U ps :=
      List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [shape] at m
    simp at m
    exact (card_le_card (inter_subset_inter vu (Subset.refl p))).trans m.le
  have len : (sizesAt V ps).length = 4 := by
    have e := congrArg List.length shape
    simpa [sizesAt] using e
  dsimp only
  rw [a,b]
  generalize sizesAt V ps = L at le len ⊢
  rcases L with _|⟨i,_|⟨j,_|⟨k,_|⟨l,_|⟨m,z⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  simp only [List.forall_mem_cons] at le
  exact gap_table ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩
    ⟨(freeSites V ps).card,by omega⟩

/-- Four positive triples and two free sites with five marks cannot be
solved in nine more tests, although the raw population fits in 512 leaves. -/
theorem four_triples_five (sep : ps.Pairwise Disjoint) (size : U.card = 14)
    (shape : sizesAt U ps = [3,3,3,3]) (can : feasible U 5 9 ps) : False := by
  have count := (sieve_card sep U 5).1
  rw [size,shape,show sieve 5 14 [3,3,3,3] = 486 by decide +kernel] at count
  obtain ⟨Q,l,r⟩ := branch_history (h := 8) can
  have x := capacity_history l
  have y := capacity_history r
  rw [count_hit,count] at y
  have z := (gaps sep size shape (V := U \ Q) sdiff_subset).1 (by omega) (by omega)
  obtain ⟨P,ll,lr⟩ := branch_history (h := 7) l
  have k := capacity_history ll
  have v := capacity_history lr
  rw [count_hit,z] at v
  have := (gaps sep size shape (V := (U \ Q) \ P) (sdiff_subset.trans sdiff_subset)).2
    (by omega)
  omega

end GroupCutoff.Strategy.Global
