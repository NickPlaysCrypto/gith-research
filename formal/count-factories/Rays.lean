import Tiles

/-! Unique decomposition of nonnegative integral solution sets.
A comparable pair gives a period. The bottom layer has lower-dimensional
slices. Order the tests for a failed coordinate to make those slices disjoint. -/
noncomputable section
namespace CountRays
open CountTiles Finset
open scoped Classical

variable {I J : Type} {s t : Set (I → ℕ)}

def Flat (s : Set (I → ℕ)) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d, a + d = b + c → d ∈ s

def bottom (v : I → ℕ) (s : Set (I → ℕ)) := {x ∈ s | ¬v ≤ x}

def rays (v : I → ℕ) (s : Set (I → ℕ)) := {x | ∃ y ∈ s, ∃ n : ℕ, y + n • v = x}

theorem uniqueRay (v x y : I → ℕ) (hx : ¬v ≤ x) (hy : ¬v ≤ y) (m n : ℕ)
    (e : x + m • v = y + n • v) : x = y ∧ m = n := by
  have le (x y : I → ℕ) (hx : ¬v ≤ x) (m n : ℕ) (e : x + m • v = y + n • v) :
      n ≤ m := by
    by_contra! h
    apply hx
    intro i
    have he := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    have := Nat.mul_le_mul_right (v i) h
    rw [Nat.succ_mul] at this
    have heq : m * v i + v i ≤ m * v i + x i := by
      rw [Nat.add_comm _ (x i), he]
      exact this.trans (Nat.le_add_left _ _)
    exact Nat.le_of_add_le_add_left heq
  have em := le_antisymm (le y x hy n m e.symm) (le x y hx m n e)
  subst n
  exact ⟨add_right_cancel e,rfl⟩

theorem grow (v : I → ℕ) (hs : Cover Tile (bottom v s)) :
    Cover Tile (rays v (bottom v s)) := by
  obtain ⟨A,_,C,hc,ec,uc⟩ := hs
  have hb (i : A) (x) (hx : x ∈ C i) : ¬v ≤ x := ((ec x).2 ⟨i,hx⟩).2
  refine ⟨A,inferInstance,fun i => rays v (C i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨K,_,u,w,hi,he⟩ := hc i
    let g : Option K → I → ℕ := fun k => k.elim v w
    have eq (r : Option K → ℕ) :
        grid u g r = grid u w (r ∘ some) + r none • v := by
      rw [grid, Fintype.sum_option, grid]
      change u + (r none • v + ∑ i, r (some i) • w i) = _
      rw [add_comm (r none • v), ← add_assoc]
      rfl
    have hv (r) : ¬v ≤ grid u w r := hb i _ (he.symm ▸ Set.mem_range_self r)
    refine ⟨Option K,inferInstance,u,g, ?_, ?_⟩
    · intro r t h
      rw [eq, eq] at h
      obtain ⟨h1,h2⟩ := uniqueRay _ _ _ (hv _) (hv _) _ _ h
      funext z
      cases z with
      | none => exact h2
      | some k => exact congrFun (hi h1) k
    · change rays v (C i) = _
      rw [he]
      ext x
      constructor
      · rintro ⟨_,⟨r,rfl⟩,n,rfl⟩
        exact ⟨fun i => i.elim n r, eq _⟩
      · rintro ⟨r,rfl⟩
        exact ⟨_,Set.mem_range_self (r ∘ some), _, (eq r).symm⟩
  · intro x
    constructor
    · rintro ⟨y,hy,n,rfl⟩
      obtain ⟨i,hi⟩ := (ec y).1 hy
      exact ⟨i,y,hi,n,rfl⟩
    · rintro ⟨i,y,hy,n,rfl⟩
      exact ⟨y,(ec y).2 ⟨i,hy⟩,n,rfl⟩
  · rintro i j _ ⟨x,hx,m,rfl⟩ ⟨y,hy,n,he⟩
    have e := (uniqueRay v y x (hb j _ hy) (hb i _ hx) n m he).1
    exact uc i j x hx (e ▸ hy)

theorem peel (hs : Flat s) (a v : I → ℕ) (ha : a ∈ s) (hb : a+v ∈ s) (hv : v ≠ 0) :
    s = rays v (bottom v s) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have pos : 0 < v i := Nat.pos_of_ne_zero hi
  ext x
  constructor
  · intro hx
    induction h : x i using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases e : v ≤ x
      · have hsub := tsub_add_cancel_of_le e
        have hmem : x-v ∈ s := hs (a+v) hb a ha x hx _ (by rw [add_assoc, add_tsub_cancel_of_le e])
        obtain ⟨y,hy,m,hm⟩ := ih ((x-v) i) (by rw [← ‹x i = n›]; exact Nat.sub_lt (pos.trans_le (e i)) pos)
          (x-v) hmem rfl
        exact ⟨y,hy,m+1,by rw [succ_nsmul, ← add_assoc, hm,hsub]⟩
      · exact ⟨x,⟨hx,e⟩,0,by simp⟩
  · rintro ⟨y,hy,n,rfl⟩
    induction n with
    | zero => simpa using hy.1
    | succ n ih =>
      exact hs a ha (a+v) hb _ ih _ (by rw [succ_nsmul]; ac_rfl)

theorem small (hs : s.Finite) : Cover Tile s := by
  let _ := hs.fintype
  exact ⟨s,inferInstance,fun y => {y.val}, fun y => point _, by simp,
    by intro i j x hi hj; exact Subtype.ext ((Set.mem_singleton_iff.mp hi).symm.trans
      (Set.mem_singleton_iff.mp hj))⟩

theorem pair [Fintype I] (hs : s.Infinite) : ∃ a ∈ s, ∃ v ≠ 0, a + v ∈ s := by
  let f := hs.natEmbedding s
  obtain ⟨g,hg⟩ := (Set.isPWO_of_wellQuasiOrderedLE s).exists_monotone_subseq
    (f := fun n => (f n).val) (fun n => (f n).property)
  have h : (f (g 0)).val ≤ (f (g 1)).val := hg (Nat.zero_le 1)
  obtain ⟨v,hv⟩ := le_iff_exists_add.mp h
  refine ⟨_, (f (g 0)).property,v,?_, hv ▸ (f (g 1)).property⟩
  intro e
  rw [e, add_zero] at hv
  exact one_ne_zero (g.injective (f.injective (Subtype.ext hv)))

def constantOff (S : Finset I) (s : Set (I → ℕ)) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∉ S, x i = y i

theorem slabs (S : Finset I)
    (ih : ∀ R : Finset I, R ⊂ S → ∀ z : Set (I → ℕ), Flat z → constantOff R z → Cover Tile z)
    (hs : Flat s) (hk : constantOff S s) (i : I) (hi : i ∈ S) (n : ℕ) :
    Cover Tile {x ∈ s | x i < n} := by
  induction n with
  | zero => simpa using (CountTiles.empty (X := I → ℕ) (P := Tile))
  | succ n prev =>
    have h : Cover Tile {x ∈ s | x i = n} := by
      apply ih _ (erase_ssubset hi)
      · rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ c ⟨hc,ec⟩ d hd
        refine ⟨hs a ha b hb c hc d hd, ?_⟩
        have e := congrFun hd i
        simp only [Pi.add_apply] at e
        omega
      · rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ j hj
        by_cases e : j = i
        · rw [e,ea,eb]
        · exact hk a ha b hb j (fun h => hj (mem_erase.mpr ⟨e,h⟩))
    have e : {x ∈ s | x i < n+1} = {x ∈ s | x i < n} ∪ {x ∈ s | x i = n} := by
      ext x; simp only [Set.mem_ofPred, Set.mem_union]; grind
    rw [e]
    exact CountTiles.append prev h (Set.disjoint_left.mpr (by
      rintro x ⟨_,h1⟩ ⟨_,h2⟩; omega))

theorem bottomCover (S : Finset I)
    (ih : ∀ R : Finset I, R ⊂ S → ∀ z : Set (I → ℕ), Flat z → constantOff R z → Cover Tile z)
    (hs : Flat s) (hk : constantOff S s) (v : I → ℕ) (hv : ∀ i ∉ S, v i = 0) :
    Cover Tile (bottom v s) := by
  suffices aux : ∀ R : Finset I, R ⊆ S → ∀ z : Set (I → ℕ), Flat z → constantOff S z →
      Cover Tile {x ∈ z | ∃ i ∈ R, x i < v i} by
    have eq : bottom v s = {x ∈ s | ∃ i ∈ S, x i < v i} := by
      ext x
      simp only [bottom, Set.mem_ofPred, Pi.le_def, not_forall, not_le]
      exact and_congr_right fun _ =>
        ⟨fun ⟨i,h⟩ => ⟨i, by by_contra e; rw [hv i e] at h; omega,h⟩,
         fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
    rw [eq]
    exact aux S (Subset.refl _) s hs hk
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ z _ _; simpa using (CountTiles.empty (X := I → ℕ) (P := Tile))
  | @insert i R hnot prev =>
    intro sub z hz he
    let d : I → ℕ := fun j => if j = i then v i else 0
    let z' := {x | d + x ∈ z}
    have hz' : Flat z' := by
      intro a ha b hb c hc x h
      exact hz (d+a) ha (d+b) hb (d+c) hc (d+x) (by
        rw [add_add_add_comm, h, ← add_add_add_comm])
    have he' : constantOff S z' := by
      intro a ha b hb j hj
      exact Nat.add_left_cancel (he (d+a) ha (d+b) hb j hj)
    have h := prev ((subset_insert _ _).trans sub) z' hz' he'
    have him : Cover Tile ((fun x => d+x) '' {x ∈ z' | ∃ j ∈ R, x j < v j}) :=
      imageTile h (AddMonoidHom.id _) d (fun _ _ _ _ h => h)
    have hs' := slabs S ih hz he i (sub (mem_insert_self _ _)) (v i)
    have eq : {x ∈ z | ∃ j ∈ insert i R, x j < v j} =
        {x ∈ z | x i < v i} ∪ ((fun x => d+x) '' {x ∈ z' | ∃ j ∈ R, x j < v j}) := by
      ext x
      constructor
      · rintro ⟨hx,j,hj,hlt⟩
        by_cases e : x i < v i
        · exact Or.inl ⟨hx,e⟩
        have hdx : d ≤ x := by intro k; by_cases h : k = i <;> simp [d,h,le_of_not_gt e]
        have ne : j ≠ i := by rintro rfl; exact e hlt
        refine Or.inr ⟨x-d, ⟨?_, j, (mem_insert.mp hj).resolve_left ne, ?_⟩,
          add_tsub_cancel_of_le hdx⟩
        · change d + (x-d) ∈ z
          rwa [add_tsub_cancel_of_le hdx]
        · simpa [d,ne] using hlt
      · rintro (⟨hx,hlt⟩ | ⟨y,⟨hy,j,hj,hlt⟩,rfl⟩)
        · exact ⟨hx,i,mem_insert_self _ _,hlt⟩
        · have ne : j ≠ i := by rintro rfl; contradiction
          exact ⟨hy,j,mem_insert_of_mem hj,by simpa [d,ne] using hlt⟩
    rw [eq]
    apply CountTiles.append hs' him
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y,_,rfl⟩
    have h : (d+y) i < v i := hx.2
    simp [d] at h

theorem decompose [Fintype I] (hs : Flat s) : Cover Tile s := by
  suffices aux : ∀ S : Finset I, ∀ z : Set (I → ℕ), Flat z → constantOff S z → Cover Tile z from
    aux univ s hs (by simp [constantOff])
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro z hz he
    rcases z.finite_or_infinite with h|h
    · exact small h
    obtain ⟨a,ha,v,hv,hb⟩ := pair h
    have off (i) (hi : i ∉ S) : v i = 0 := by
      have h' := he a ha _ hb i hi
      simp only [Pi.add_apply] at h'
      omega
    rw [peel hz a v ha hb hv]
    exact grow v (bottomCover S ih hz he v off)

end CountRays
