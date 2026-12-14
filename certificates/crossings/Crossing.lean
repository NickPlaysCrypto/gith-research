import Match
import Individual
open Finset
namespace GroupCutoff.Strategy.Reserve
set_option maxHeartbeats 2000000
variable {n : ℕ} {s : State n} {A : Items n} {tree : Strategy n} {T : Blocks n}

/-- Charged queries on the actual path of A. A stored pool can be used at most
once for a charge. Each charge must occur on a positive answer. -/
inductive Trace (A : Items n) : Blocks n → Strategy n → ℕ → Prop
  | leaf (T : Blocks n) (X : Items n) : Trace A T (.leaf X) 0
  | no {T U q l r j k} (h : Disjoint A q) (m : Record T q false U j)
      (rest : Trace A U l k) : Trace A T (.test q l r) (k+(j-1))
  | yes {T U q l r j k} (h : ¬ Disjoint A q) (m : Record T q true U j)
      (rest : Trace A U r k) : Trace A T (.test q l r) (k+(j-1))

def depthOn (A : Items n) : Strategy n → ℕ
  | leaf _ => 0
  | test q l r => (if Disjoint A q then depthOn A l else depthOn A r)+1

theorem depth_le (A : Items n) (tree : Strategy n) : depthOn A tree ≤ tree.height := by
  induction tree with
  | leaf => exact le_rfl
  | test q l r il ir => simp only [depthOn,height];split <;> omega

theorem witness {H : Blocks n} (tree : Strategy n) (h : Valid s) (cov : Covered s.u s.t H)
    (correct : ∀ A, s.admits A → tree.result A = A) :
    ∃ A, s.admits A ∧ ∃ k, Trace A H tree k ∧
      s.p.card + W s.d s.b ≤ depthOn A tree + k + s.t.card + 1 := by
  induction tree generalizing s H with
  | leaf X =>
    have len := h.size
    have spare := h.spare
    obtain ⟨x,xu⟩ := card_pos.mp (show 0 < s.u.card by omega)
    obtain ⟨A,a,_⟩ := excluding h x xu
    have sub : A ⊆ s.f := by
      intro y ya
      rcases mem_union.mp (a.2.1 ya) with yu|yf
      · obtain ⟨B,b,yb⟩ := excluding h y yu
        have eq : A = B := (correct A a).symm.trans (correct B b)
        exact False.elim (yb (eq ▸ ya))
      exact yf
    have := card_le_card sub
    have := a.2.2.1
    refine ⟨A,a,0,.leaf _ _,?_⟩
    simp only [depthOn];unfold W;split_ifs <;> omega
  | test q l r il ir =>
    obtain ⟨v,a,j,hv,move,sub,cost,step⟩ := advance h q
    obtain ⟨H',mv,cov'⟩ := translate h.pack.triples
      (fun C m D l => h.pack.apart C (mem_union_right _ m) D (mem_union_right _ l))
      cov sub (fun C m => (hv.pack.triples C m).1) move
    cases a with
    | false =>
      have ans : ∀ A, v.admits A → Disjoint A q := fun A t => (step A t).2
      obtain ⟨A,a,k,tr,b⟩ := il hv cov' (fun A t => by
        simpa only [result,if_pos (ans A t)] using correct A (step A t).1)
      refine ⟨A,(step A a).1,k+(j-1),.no (ans A a) mv tr,?_⟩
      rw [depthOn,if_pos (ans A a)];omega
    | true =>
      have ans : ∀ A, v.admits A → ¬ Disjoint A q := fun A t => (step A t).2
      obtain ⟨A,a,k,tr,b⟩ := ir hv cov' (fun A t => by
        simpa only [result,if_neg (ans A t)] using correct A (step A t).1)
      refine ⟨A,(step A a).1,k+(j-1),.yes (ans A a) mv tr,?_⟩
      rw [depthOn,if_neg (ans A a)];omega

/-- A lower bound on a single realizable path, counting only charged crossings. -/
theorem pathBound (d : ℕ) (hn : d < n) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A) :
    ∃ A, A.card = d ∧ ∃ k, Trace A ∅ tree k ∧
      W d (n-d) ≤ depthOn A tree + k + 1 := by
  let init : State n := ⟨univ,∅,∅,∅,d,n-d⟩
  have valid : Valid init := by
    refine ⟨by simp [init],⟨by simp [init],by simp [init],by simp [init]⟩,
      by simp [init],by dsimp [init];omega,?_⟩
    simp [init,Nat.add_sub_of_le hn.le]
  have size : ∀ A, init.admits A → A.card = d := fun A a => by simpa [init] using a.2.2.1
  obtain ⟨A,a,k,tr,b⟩ := witness (H := ∅) tree valid (by simp [Covered,init]) fun A m => correct A (size A m)
  exact ⟨A,size A a,k,tr,by simpa [init] using b⟩

theorem crossingNeeded (d : ℕ) (hn : d < n) (h : n ≤ 3*d) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A) (short : tree.height < n-1) :
    ∃ A, A.card = d ∧ ∃ k, Trace A ∅ tree k ∧ 0 < k ∧
      n ≤ depthOn A tree + k + 1 := by
  obtain ⟨A,c,k,t,b⟩ := pathBound d hn tree correct
  have := depth_le A tree
  have w : W d (n-d) = n := by unfold W;split_ifs <;> omega
  exact ⟨A,c,k,t,by omega,by omega⟩

theorem noMixBound (d : ℕ) (hn : d < n) (h : n ≤ 3*d) (tree : Strategy n)
    (correct : ∀ A, A.card = d → tree.result A = A)
    (clean : ∀ A, A.card = d → ∀ k, Trace A ∅ tree k → k = 0) :
    n-1 ≤ tree.height := by
  by_contra! lt
  obtain ⟨A,c,k,t,pos,_⟩ := crossingNeeded d hn h tree correct lt
  exact Nat.ne_of_gt pos (clean A c k t)

end GroupCutoff.Strategy.Reserve
