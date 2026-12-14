import Bridge

open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u n h d m : ℕ} {f : ℕ → Fin u} {cs : List ℕ} {w : State}

inductive Plan where
  | guess (j : ℕ)
  | ask (pool : ℕ) (no yes : Plan)

def play (cs : List ℕ) : Plan → ℕ → ℕ → Bool
  | .guess j, _, y => y == (1 <<< (16*j))
  | .ask _ _ _, 0, _ => false
  | .ask p no yes, k+1, y =>
    let hit := y &&& combine cs p
    play cs no k (y ^^^ hit) && play cs yes k hit

theorem realize (good : Valid w m cs) (hf : Label w.n f)
    (P : Plan) (y : ℕ) (ok : play cs P h y) :
    ∃ s : Strategy u, s.height ≤ h ∧ ∀ j < m, bit y j = true →
      s.result ((point cs j).image f) = (point cs j).image f := by
  induction P generalizing y h with
  | guess k =>
    refine ⟨leaf ((point cs k).image f),Nat.zero_le _,?_⟩
    intro j _ a
    rw [play,beq_iff_eq] at ok
    rw [bit,ok,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at a
    rw [show j = k by omega];rfl
  | ask p no yes ih jh =>
    cases h with
    | zero => contradiction
    | succ k =>
      rw [play,Bool.and_eq_true] at ok
      obtain ⟨l,hl,left⟩ := ih _ ok.1
      obtain ⟨r,hr,right⟩ := jh _ ok.2
      refine ⟨test ((mask w.n p).image f) l r,by rw [height];omega,?_⟩
      intro j hj a
      have s := (good.live j hj).1
      have e := (image_hit (r := p) hf s).trans (combine_hit cs p j).symm
      rw [result]
      split
      · rename_i off
        have b : bit (combine cs p) j = false := Bool.eq_false_iff.mpr
          (fun b => e.mpr b off)
        apply left _ hj
        simp only [bit] at a b
        simp [bit,a,b]
      · rename_i on
        have b := e.mp on
        apply right _ hj
        simp only [bit] at a b
        simp [bit,a,b]

def upper (n d h r m : ℕ) (cs : List ℕ) (P : Plan) :=
  samples ⟨n,d,h,sets r⟩ m cs && play cs P h (grid m) &&
    Profile.populations d r (Profile.triples r n) == m

theorem upper_ok {U : Items u} {ps : List (Items u)} {r : ℕ}
    (sep : ps.Pairwise Disjoint) (len : ps.length = r)
    (width : ∀ p ∈ ps, (U ∩ p).card = 3) (size : U.card = 3*r+2)
    {P : Plan} (ok : upper (3*r+2) d h r m cs P) : feasible U d h ps := by
  simp only [upper,Bool.and_eq_true,beq_iff_eq] at ok
  have valid := sample_ok ok.1.1
  obtain ⟨f,hf,sub,cover⟩ := layout sep width (by omega)
  rw [len] at hf sub cover
  obtain ⟨s,ht,acts⟩ := realize valid (f := f) hf _ _ ok.1.2
  let X := fun j => (point cs j).image f
  have inj : Set.InjOn X (range m : Set ℕ) := by
    intro j hj k hk eq
    exact valid.uniq hj hk (image_inj hf (valid.live j (mem_range.mp hj)).1
      (valid.live k (mem_range.mp hk)).1 eq)
  have inc : (range m).image X ⊆ family U d ps := by
    intro A a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    have l := valid.live j (mem_range.mp hj)
    refine (family_iff ..).mpr ⟨?_,?_,?_⟩
    · intro x b
      obtain ⟨i,hi,rfl⟩ := mem_image.mp b
      exact sub i (mem_range.mp (l.1 hi))
    · rw [show X j = (point cs j).image f by rfl,card_image_of_injOn (inj_on hf l.1)]
      exact l.2.1
    · intro p hp
      obtain ⟨q,hq,hit⟩ := cover p hp
      obtain ⟨i,hi,b⟩ := l.2.2 q hq
      exact not_disjoint_iff.mpr ⟨f i,mem_image_of_mem f hi,hit i (mem_range.mp (l.1 hi)) b⟩
  have eq : (range m).image X = family U d ps := by
    apply eq_of_subset_of_card_le inc
    rw [card_image_of_injOn inj,card_range,← Profile.card,Profile.tab_triples sep width,
      size,len,ok.2]
  refine ⟨s,ht,?_⟩
  intro A a
  rw [← eq] at a
  obtain ⟨j,hj,rfl⟩ := mem_image.mp a
  exact acts j (mem_range.mp hj) (by rw [grid_bit,decide_eq_true_eq];exact mem_range.mp hj)

end GroupCutoff.Strategy.Sparse
