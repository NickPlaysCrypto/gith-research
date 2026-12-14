import Route
open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u n d h i p q r ban : ℕ} {X : Points} {rs : List ℕ}

def cutRows (i : ℕ) (rs : List ℕ) := rs.filter fun p => !(p.testBit i)

theorem cut_rows (hit : FitsRows X rs) (i : ℕ) : FitsRows (X.erase i) (cutRows i rs) := by
  intro p hp
  obtain ⟨a,b⟩ := List.mem_filter.mp hp
  obtain ⟨j,hj,bit⟩ := hit p a
  exact ⟨j,mem_erase.mpr ⟨by rintro rfl; simp [bit] at b,hj⟩,bit⟩

def off (ban p q : ℕ) := ((p &&& q) &&& ban) == (p &&& q)
def packRows (rs : List ℕ) (ban : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => rs.contains p && ps.all (off ban p) && packRows rs ban ps

theorem packed_lower (hits : FitsRows X rs) (free : ¬Hit X ban)
    (ps : List ℕ) (ok : packRows rs ban ps) : ps.length ≤ X.card := by
  suffices each : ∀ Y : Points, Y ⊆ X → FitsRows Y ps → ps.length ≤ Y.card by
    apply each X (Subset.refl _)
    intro p m
    apply hits
    clear each
    induction ps with
    | nil => contradiction
    | cons a as ih =>
      simp only [packRows,Bool.and_eq_true,List.contains_iff_mem] at ok
      rcases List.mem_cons.mp m with e|k
      · exact e ▸ ok.1.1
      · exact ih ok.2 k
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [packRows,Bool.and_eq_true,List.all_eq_true,off,beq_iff_eq] at ok
    intro Y sub hy
    obtain ⟨i,mi,ip⟩ := hy p (List.mem_cons_self ..)
    have rest : FitsRows (Y.erase i) ps := by
      intro q mq
      obtain ⟨j,mj,jq⟩ := hy q (List.mem_cons_of_mem _ mq)
      refine ⟨j,mem_erase.mpr ⟨?_,mj⟩,jq⟩
      rintro rfl
      have eq := congrArg (fun a : ℕ => a.testBit j) (ok.1.2 q mq)
      simp only [Nat.testBit_and,ip,jq,Bool.true_and] at eq
      exact free ⟨j,sub mj,eq⟩
    have b := ih ok.2 _ ((erase_subset ..).trans sub) rest
    rw [card_erase_of_mem mi] at b
    rw [List.length_cons]
    have := card_pos.mpr ⟨_,mi⟩
    omega

inductive EmptyProof where
  | stop
  | pack (ps : List ℕ)
  | cut (i : ℕ) (out inside : EmptyProof)

def vacant : EmptyProof → ℕ → List ℕ → ℕ → Bool
  | .stop, d, rs, ban => force rs ban || (d == 0 && !rs.isEmpty)
  | .pack ps, d, rs, ban => decide (d < ps.length) && packRows rs ban ps
  | .cut i a b, d, rs, ban =>
    vacant a d rs (ban ||| (1 <<< i)) && vacant b (d-1) (cutRows i rs) ban

theorem vacant_ok (e : EmptyProof) (ok : vacant e d rs ban)
    (hits : FitsRows X rs) (small : X.card ≤ d) (free : ¬Hit X ban) : False := by
  induction e generalizing X d rs ban with
  | stop =>
    rw [vacant,Bool.or_eq_true] at ok
    rcases ok with a|b
    · exact free (imply hits a)
    simp only [Bool.and_eq_true,beq_iff_eq] at b
    cases rs with
    | nil => simp at b
    | cons p _ =>
      obtain ⟨i,m,_⟩ := hits p (List.mem_cons_self ..)
      have := card_pos.mpr ⟨i,m⟩
      omega
  | pack ps =>
    rw [vacant,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (Nat.not_le.mpr ok.1) ((packed_lower hits free ps ok.2).trans small)
  | cut i a b ih jh =>
    rw [vacant,Bool.and_eq_true] at ok
    by_cases m : i ∈ X
    · apply jh ok.2 (cut_rows hits i)
      · rw [card_erase_of_mem m];omega
      · rintro ⟨j,mj,k⟩;exact free ⟨j,(mem_erase.mp mj).2,k⟩
    · apply ih ok.1 hits small
      rintro ⟨j,mj,k⟩
      rw [Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq] at k
      exact k.elim (fun t => free ⟨j,mj,t⟩) (fun e => m (e.symm ▸ mj))

/-- A terminal link can prove that all lifted inputs take the specified
side, including when a different pool induces the same partition. -/
def sideCheck (v : State) (r : Route) (q : ℕ) (yes : Bool) (e : EmptyProof) : Bool :=
  if yes then pin r q || vacant e v.d v.rows (pull r.m q)
  else !(pin r q) && vacant e v.d (pull r.m q :: v.rows) 0

theorem side_ok {v : State} {a : Route} {yes : Bool} {e : EmptyProof}
    (ok : sideCheck v a q yes e) (len : a.m.length = v.n)
    (live : Live v X) : Hit (lift a X) q ↔ yes = true := by
  rw [lift_hit len live]
  cases yes with
  | true =>
    rw [sideCheck,if_pos rfl,Bool.or_eq_true] at ok
    refine ⟨fun _ => rfl,fun _ => ok.imp_right fun z => ?_⟩
    exact of_not_not (vacant_ok e z live.2.2 live.2.1.le)
  | false =>
    simp only [sideCheck,Bool.false_eq_true,if_false,Bool.and_eq_true] at ok
    refine ⟨fun a => False.elim ?_,fun z => by contradiction⟩
    revert a
    rintro (p|hit)
    · have := ok.1; simp_all
    · apply vacant_ok e ok.2 _ live.2.1.le
      · simp [Hit]
      · intro p m
        rcases List.mem_cons.mp m with rfl|k
        · exact hit
        · exact live.2.2 _ k

end GroupCutoff.Strategy.Sparse
