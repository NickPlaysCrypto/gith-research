import Sparse

open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u n d h i p q : ℕ} {f : ℕ → Fin u} {X : Points} {w v : State}

/-- Pull a row back under a sparse site injection. -/
def pull : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::as, r => Nat.bit (r.testBit a) (pull as r)

theorem pull_at (m : List ℕ) (r : ℕ) (lt : i < m.length) :
    (pull m r).testBit i = r.testBit (At m i) := by
  induction m generalizing i with
  | nil => simp at lt
  | cons a as ih =>
    cases i with
    | zero => rw [pull,Nat.testBit_bit_zero];rfl
    | succ i => rw [pull,Nat.testBit_bit_succ];exact ih (Nat.lt_of_succ_lt_succ lt)

def force (rs : List ℕ) (q : ℕ) : Bool := rs.any fun r => (r &&& q) == r

theorem imply {rs : List ℕ} (hits : FitsRows X rs) (ok : force rs q) : Hit X q := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp ok
  obtain ⟨i,hi,t⟩ := hits r hr
  refine ⟨i,hi,?_⟩
  have a : (r &&& q).testBit i = true := by rw [beq_iff_eq.mp e,t]
  rw [Nat.testBit_and,Bool.and_eq_true] at a;exact a.2

structure Route where
  fixed : List ℕ
  m : List ℕ

def lift (r : Route) (X : Points) := X.image (At r.m) ∪ r.fixed.toFinset
def pin (r : Route) (q : ℕ) := r.fixed.any (fun a => q.testBit a)
def indices (n : ℕ) (r : Route) : Bool :=
  (r.fixed ++ r.m).all (fun a => decide (a < n)) && decide (r.fixed ++ r.m).Nodup

def embed (n d : ℕ) (rs : List ℕ) (v : State) (r : Route) : Bool :=
  r.m.length == v.n && v.d + r.fixed.length == d && indices n r &&
    rs.all fun q => pin r q || force v.rows (pull r.m q)

structure Sound (n d : ℕ) (rs : List ℕ) (v : State) (r : Route) : Prop where
  len : r.m.length = v.n
  inside : ∀ i < v.n, At r.m i < n
  one : ∀ i < v.n, ∀ j < v.n, At r.m i = At r.m j → i = j
  off : ∀ X, Live v X → Disjoint (X.image (At r.m)) r.fixed.toFinset
  good : ∀ X, Live v X → Live ⟨n,d,0,rs⟩ (lift r X)

theorem lift_hit {r : Route} (len : r.m.length = v.n) (live : Live v X) :
    Hit (lift r X) q ↔ pin r q = true ∨ Hit X (pull r.m q) := by
  simp only [pin,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,e⟩
    rcases mem_union.mp ha with k|k
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp k
      exact Or.inr ⟨i,hi,by rwa [pull_at _ _ (by rw [len];exact mem_range.mp (live.1 hi))]⟩
    · exact Or.inl ⟨a,List.mem_toFinset.mp k,e⟩
  · rintro (⟨a,ha,e⟩|⟨i,hi,e⟩)
    · exact ⟨a,mem_union_right _ (List.mem_toFinset.mpr ha),e⟩
    · exact ⟨At r.m i,mem_union_left _ (mem_image_of_mem _ hi),by
        rwa [pull_at _ _ (by rw [len];exact mem_range.mp (live.1 hi))] at e⟩

theorem embed_ok {rs : List ℕ} {r : Route} (ok : embed n d rs v r) : Sound n d rs v r := by
  simp only [embed,indices,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,List.nodup_append] at ok
  obtain ⟨⟨⟨len,c⟩,le,ff,mm,apart⟩,rows⟩ := ok
  have atMem (i : ℕ) (lt : i < v.n) : At r.m i ∈ r.m := by
    rw [← len] at lt
    simp [At,List.getElem?_eq_getElem lt]
  have inside (i : ℕ) (lt : i < v.n) : At r.m i < n :=
    le _ (List.mem_append_right _ (atMem i lt))
  have one (i : ℕ) (li : i < v.n) (j : ℕ) (lj : j < v.n) (e : At r.m i = At r.m j) :
      i = j := by
    rw [← len] at li lj
    simp only [At,List.getElem?_eq_getElem li,List.getElem?_eq_getElem lj,Option.getD_some] at e
    exact mm.getElem_inj_iff.mp e
  have off (X : Points) (hx : Live v X) : Disjoint (X.image (At r.m)) r.fixed.toFinset := by
    apply disjoint_left.mpr
    intro a ha b
    obtain ⟨i,m,rfl⟩ := mem_image.mp ha
    exact apart _ (List.mem_toFinset.mp b) _ (atMem i (mem_range.mp (hx.1 m))) rfl
  refine ⟨len,inside,one,off,?_⟩
  intro X hx
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply mem_range.mpr
    rcases mem_union.mp ha with m|m
    · obtain ⟨i,b,rfl⟩ := mem_image.mp m
      exact inside i (mem_range.mp (hx.1 b))
    · exact le _ (List.mem_append_left _ (List.mem_toFinset.mp m))
  · have inj : Set.InjOn (At r.m) (X : Set ℕ) :=
      fun i a j b => one i (mem_range.mp (hx.1 a)) j (mem_range.mp (hx.1 b))
    rw [lift,card_union_of_disjoint (off X hx),card_image_of_injOn inj,
      List.toFinset_card_of_nodup ff,hx.2.1]; exact c
  · intro q hq
    exact (lift_hit len hx).mpr ((rows _ hq).imp_right (imply hx.2.2))

theorem remove_fixed (Z : Items u) (s : Strategy u) :
    ∃ t : Strategy u, t.height ≤ s.height ∧ ∀ A : Items u, Disjoint A Z →
      s.result (A ∪ Z) = A ∪ Z → t.result A = A := by
  induction Z using Finset.induction_on generalizing s with
  | empty => exact ⟨s,le_rfl,by simp⟩
  | insert x Z fresh ih =>
    obtain ⟨t,ht,ok⟩ := ih (fixOne x s)
    refine ⟨t,ht.trans (fixOne_height ..),?_⟩
    intro A dis good
    obtain ⟨xa,off⟩ := disjoint_insert_right.mp dis
    apply ok A off
    rw [union_insert] at good
    rw [fixOne_spec,good,erase_insert (by simp [xa,fresh])]

theorem transport {rs : List ℕ} {r : Route} {s : Strategy u}
    (a : Sound n d rs v r) (bad : Bad v) (hf : Label n f) (ht : s.height ≤ v.h)
    (ok : ∀ X, Live v X → s.result ((lift r X).image f) = (lift r X).image f) : False := by
  let g := f ∘ At r.m
  have gl : Label v.n g := fun i hi j hj e =>
    a.one i hi j hj (hf _ (a.inside i hi) _ (a.inside j hj) e)
  obtain ⟨t,lo,good⟩ := remove_fixed (r.fixed.toFinset.image f) s
  apply bad g gl t (lo.trans ht)
  intro X live
  have z := ok X live
  rw [lift,image_union,image_image] at z
  apply good _ _ z
  apply disjoint_left.mpr
  intro b hb m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨j,hj,e⟩ := mem_image.mp m
  have y := a.good X live
  have jn : j < n := mem_range.mp (y.1 (mem_union_right _ hj))
  have eq := hf j jn _ (a.inside i (mem_range.mp (live.1 hi))) e
  exact disjoint_left.mp (a.off X live) (mem_image_of_mem _ hi) (eq ▸ hj)

end GroupCutoff.Strategy.Sparse
