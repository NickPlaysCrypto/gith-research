import Exclude
import Sweep
open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u n d h i j m p q : ℕ} {w v : State} {cs : List ℕ} {f : ℕ → Fin u}

def Good (db : List State) := ∀ v ∈ db, Bad v

theorem nil : Good [] := by simp [Good]
theorem cons {db : List State} (head : Bad w) (tail : Good db) : Good (w::db) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|b
  · subst x;exact head
  · exact tail _ b

def reduced (w : State) (i : ℕ) : State :=
  ⟨w.n,w.d-1,w.h-1,cutRows i w.rows⟩

def pivot (w v : State) (i j : ℕ) (r : Route) : Bool :=
  decide (i < w.n ∧ j < w.n ∧ j ≠ i ∧ 0 < w.d) &&
  w.rows.all (fun q => !(q.testBit i) || q.testBit j) &&
  v.h == w.h-1 && decide (i ∉ r.fixed ++ r.m) &&
  embed w.n (w.d-1) (cutRows i w.rows) v r

theorem pivot_ok (bad : Bad v) (i j : ℕ) (r : Route)
    (ok : pivot w v i j r) : Bad w := by
  simp only [pivot,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',List.mem_append,
    not_or] at ok
  obtain ⟨⟨⟨⟨⟨a,b,ne,hd⟩,dom⟩,ht⟩,off⟩,e⟩ := ok
  intro u f hf s h good
  let U := (range w.n).image f
  let ps := rowsAt w.n f w.rows
  have can : feasible U w.d w.h ps := by
    refine ⟨s,h,?_⟩
    intro A m
    obtain ⟨X,l,rfl⟩ := decode (h := w.h) hf m
    exact good X l
  have cov (p : Items u) (mp : p ∈ ps) (xp : f i ∈ p) : f j ∈ p := by
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mp
    obtain ⟨k,hk,eq⟩ := mem_image.mp xp
    obtain ⟨lt,t⟩ := mask_mem.mp hk
    have z := dom q mq
    rw [hf _ lt _ a eq] at t
    exact mem_image_of_mem f (mask_mem.mpr ⟨b,z.resolve_left (by simp [t])⟩)
  obtain ⟨t,low,yes⟩ := Global.dominate_one (mem_image_of_mem f (mem_range.mpr a))
    (mem_image_of_mem f (mem_range.mpr b)) (fun z => ne (hf _ b _ a z)) hd cov can
  have sound := embed_ok e
  apply transport sound bad hf (s := t) (by omega)
  intro X hx
  have sub := (sound.good X hx).1
  have miss : i ∉ lift r X := by
    intro k
    rcases mem_union.mp k with img|fix
    · obtain ⟨l,hl,eq⟩ := mem_image.mp img
      have lt : l < r.m.length := by rw [sound.len];exact mem_range.mp (hx.1 hl)
      apply off.2
      rw [← eq]
      simp [At,List.getElem?_eq_getElem lt]
    · exact off.1 (List.mem_toFinset.mp fix)
  apply yes
  refine (family_iff ..).mpr ⟨subset_sdiff.mpr ⟨image_mono f sub,?_⟩,?_,?_⟩
  · rw [disjoint_singleton_right]
    intro m
    obtain ⟨l,hl,eq⟩ := mem_image.mp m
    exact miss ((hf l (mem_range.mp (sub hl)) i a eq) ▸ hl)
  · rw [card_image_of_injOn (inj_on hf sub)]
    exact (sound.good X hx).2.1
  · intro p hp
    obtain ⟨pm,dis⟩ := List.mem_filter.mp hp
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp pm
    have nt : ¬ q.testBit i = true := fun k => disjoint_singleton_left.mp
      (of_decide_eq_true dis) (mem_image_of_mem f (mask_mem.mpr ⟨a,k⟩))
    exact (image_hit hf sub).mpr ((sound.good X hx).2.2 q
      (List.mem_filter.mpr ⟨mq,by simp [nt]⟩))

structure Step where
  index : ℕ
  path : Route
  yes : Bool
  proof : EmptyProof

def checkStep (w : State) (db : List State) (q : ℕ) (t : Step) : Bool :=
  match db[t.index]? with
  | none => false
  | some v => v.h == w.h-1 && embed w.n w.d w.rows v t.path &&
    sideCheck v t.path q t.yes t.proof

theorem check_step {db : List State} (a : Good db) {t : Step} (e : checkStep w db q t)
    (hf : Label w.n f) {s : Strategy u} (ht : s.height ≤ w.h-1)
    (side : OnSide w q t.yes f s) : False := by
  unfold checkStep at e
  split at e
  · contradiction
  rename_i v hv
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have b := embed_ok e.1.2
  apply transport b (a v (List.mem_of_getElem? hv)) hf (s := s) (by omega)
  exact fun X hx => side _ (b.good X hx) (side_ok e.2 b.len hx)

def checkSplit (w : State) (db : List State) (m : ℕ) (cs : List ℕ) (ts : List Step) :=
  decide (0 < w.h) && samples w m cs &&
    (sweep (checkStep w db) m (2^(w.h-1)) cs 0 0 0 ts).isSome

theorem chop {X : Points} (sub : X ⊆ range n) : Hit X (q % 2^n) ↔ Hit X q := by
  constructor
  · rintro ⟨i,hi,t⟩
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at t
    exact ⟨i,hi,t.2⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨i,hi,by simp [Nat.testBit_mod_two_pow,t,mem_range.mp (sub hi)]⟩

theorem split_ok {db : List State} (a : Good db) (m : ℕ) (cs : List ℕ) (ts : List Step)
    (ok : checkSplit w db m cs ts) : Bad w := by
  simp only [checkSplit,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
  obtain ⟨⟨pos,mat⟩,us,run⟩ := ok
  have va := sample_ok mat
  intro u f hf s ht good
  obtain ⟨q,l,r,hl,hr,left,right⟩ := branch s good ht pos
  have yes (z : ℕ) (sub : ∀ j < m, bit z j = true → Hit (point cs j) q) :
      score m z ≤ 2^(w.h-1) :=
    (side_capacity va hf right (fun j b t => ⟨fun _ => rfl,fun _ => sub j b t⟩)).trans
      (Nat.pow_le_pow_right (by decide) hr)
  have no (z : ℕ) (sub : ∀ j < m, bit z j = true → ¬Hit (point cs j) q) :
      score m z ≤ 2^(w.h-1) :=
    (side_capacity va hf left (fun j b t => ⟨fun z => (sub j b t z).elim,
      by simp⟩)).trans (Nat.pow_le_pow_right (by decide) hl)
  have start : Seen cs m q 0 0 := by intro j _;simp [bit]
  obtain ⟨t,v⟩ := swept (checkStep w db) yes no cs (k := 0) (by simp) (Nat.zero_le _) start
    (ts := ts) (us := us) (by simpa only [pow_zero,Nat.mod_one] using run)
  rw [va.size] at v
  cases b : t.yes with
  | true =>
    apply check_step a v hf hr
    rw [b]
    intro X x h
    exact right X x ((chop x.1).symm.trans h)
  | false =>
    apply check_step a v hf hl
    rw [b]
    intro X x h
    exact left X x ((chop x.1).symm.trans h)

theorem count_ok (m : ℕ) (cs : List ℕ)
    (ok : (samples w m cs && decide (2^w.h < m)) = true) : Bad w := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact cap_bad (sample_ok ok.1) ok.2

end GroupCutoff.Strategy.Sparse
