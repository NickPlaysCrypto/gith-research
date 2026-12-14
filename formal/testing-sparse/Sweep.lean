import Samples
open Finset
namespace GroupCutoff.Strategy.Sparse
variable {u m cap q i k y : ℕ} {w : State} {cs : List ℕ} {f : ℕ → Fin u}

/-- Count only certified distinct inputs on this side. The sample need
not exhaust the family. -/
theorem side_capacity (va : Valid w m cs) (hf : Label w.n f)
    {s : Strategy u} {b : Bool} (side : OnSide w q b f s)
    (sub : ∀ j < m, bit y j = true → (Hit (point cs j) q ↔ b = true)) :
    score m y ≤ 2^s.height := by
  refine (score_bound m y).trans (le_trans ?_ (answer_capacity s))
  apply card_le_card_of_injOn (fun j => (point cs j).image f)
  · intro j hj
    obtain ⟨jj,a⟩ := mem_filter.mp hj
    have lt := mem_range.mp jj
    have ok := side _ (va.live j lt) (sub j lt a)
    change (point cs j).image f ∈ s.answers
    simpa only [ok] using result_mem s ((point cs j).image f)
  · intro j a l b eq
    have ja := (mem_filter.mp a).1
    have lb := (mem_filter.mp b).1
    exact va.uniq ja lb (image_inj hf (va.live j (mem_range.mp ja)).1
      (va.live l (mem_range.mp lb)).1 eq)

theorem cap_bad (va : Valid w m cs) (over : 2^w.h < m) : Bad w := by
  intro u f hf s ht ok
  apply Nat.not_le_of_gt over
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  rw [← card_range m]
  apply le_trans _ (answer_capacity s)
  apply card_le_card_of_injOn (fun j => (point cs j).image f)
  · intro j hj
    have e := ok _ (va.live j (mem_range.mp hj))
    change (point cs j).image f ∈ s.answers
    simpa only [e] using result_mem s ((point cs j).image f)
  · intro j a l b eq
    exact va.uniq a b (image_inj hf (va.live j (mem_range.mp a)).1
      (va.live l (mem_range.mp b)).1 eq)

/-- The stream contains one witness only at a still-possible partition.
A positive overflow prunes the complete subtree of extensions. -/
def sweep {α : Type} (test : ℕ → α → Bool) (m cap : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List α → Option (List α)
  | [], _, p, y, ts =>
    if cap < score m (grid m ^^^ y) then some ts else
      match ts with
      | [] => none
      | t::us => if test p t then some us else none
  | c::rest, k, p, y, ts =>
    match sweep test m cap rest (k+1) p y ts with
    | none => none
    | some us =>
      if cap < score m (y ||| c) then some us
      else sweep test m cap rest (k+1) (p + 2^k) (y ||| c) us

def Seen (cs : List ℕ) (m q k y : ℕ) :=
  ∀ j < m, bit y j = true ↔ ∃ i ∈ point cs j, i < k ∧ q.testBit i = true

theorem advance {c : ℕ} (seen : Seen cs m q k y) (col : cs[k]? = some c)
    (hit : q.testBit k = true) : Seen cs m q (k+1) (y ||| c) := by
  intro j lt
  have h : k < cs.length := (List.getElem?_eq_some_iff.mp col).choose
  have eq : At cs k = c := by simp [At,col]
  have a : bit (y ||| c) j = true ↔ bit y j = true ∨ bit c j = true := by
    simp [bit]
  rw [a,seen j lt]
  constructor
  · rintro (⟨i,hi,b,t⟩|t)
    · exact ⟨i,hi,by omega,t⟩
    · exact ⟨k,mem_filter.mpr ⟨mem_range.mpr h,eq.symm ▸ t⟩,by omega,hit⟩
  · rintro ⟨i,hi,b,t⟩
    by_cases e : i = k
    · subst i;exact Or.inr (eq ▸ (mem_filter.mp hi).2)
    · exact Or.inl ⟨i,hi,by omega,t⟩

theorem advance_zero (seen : Seen cs m q k y) (miss : q.testBit k = false) :
    Seen cs m q (k+1) y := by
  intro j lt
  rw [seen j lt]
  constructor
  · rintro ⟨i,m,a,b⟩;exact ⟨i,m,by omega,b⟩
  · rintro ⟨i,m,a,b⟩
    have ne : i ≠ k := by rintro rfl; rw [miss] at b;contradiction
    exact ⟨i,m,by omega,b⟩

theorem trunc (q k : ℕ) :
    q % 2^(k+1) = if q.testBit k then q % 2^k + 2^k else q % 2^k := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases (show q / 2^k % 2 = 0 ∨ q / 2^k % 2 = 1 by omega) with a|a <;> simp [a]

theorem swept {α : Type} (test : ℕ → α → Bool)
    (yes : ∀ z, (∀ j < m, bit z j = true → Hit (point cs j) q) → score m z ≤ cap)
    (no : ∀ z, (∀ j < m, bit z j = true → ¬Hit (point cs j) q) → score m z ≤ cap)
    (rest : List ℕ) (tail : cs.drop k = rest) (bound : k ≤ cs.length) (seen : Seen cs m q k y)
    {ts us : List α} (pass : sweep test m cap rest k (q % 2^k) y ts = some us) :
    ∃ t, test (q % 2^cs.length) t = true := by
  induction rest generalizing ts us k y with
  | nil =>
    have eq : k = cs.length := by have := List.drop_eq_nil_iff.mp tail;omega
    have low : score m (grid m ^^^ y) ≤ cap := by
      apply no
      intro j hj a b
      obtain ⟨i,hi,t⟩ := b
      have h := (seen j hj).mpr ⟨i,hi,eq.symm ▸ mem_range.mp (mem_filter.mp hi).1,t⟩
      have g : bit (grid m) j = true := by rw [grid_bit,decide_eq_true_eq];exact hj
      simp only [bit,Nat.testBit_xor] at h g a
      simp [h,g] at a
    cases ts with
    | nil => simp [sweep,Nat.not_lt.mpr low] at pass
    | cons t ts =>
      simp only [sweep,if_neg (Nat.not_lt.mpr low)] at pass
      refine ⟨t,?_⟩
      rw [← eq]
      split at pass <;> first | assumption | contradiction
  | cons c rest ih =>
    have col : cs[k]? = some c := by rw [← List.head?_drop,tail];rfl
    have next : cs.drop (k+1) = rest := by rw [← List.drop_drop,tail];rfl
    have b : k+1 ≤ cs.length := (List.getElem?_eq_some_iff.mp col).choose
    rw [sweep] at pass
    cases t : sweep test m cap rest (k+1) (q % 2^k) y ts with
    | none => rw [t] at pass;contradiction
    | some mid =>
      rw [t] at pass
      cases a : q.testBit k with
      | false =>
        apply ih next b (advance_zero seen a) (ts := ts) (us := mid) _
        rwa [trunc,if_neg (by simp [a])]
      | true =>
        have s := advance seen col a
        have low : score m (y ||| c) ≤ cap := by
          apply yes
          intro j hj z
          obtain ⟨i,m,_,w⟩ := (s j hj).mp z
          exact ⟨i,m,w⟩
        apply ih next b s (ts := mid) (us := us) _
        rw [trunc,if_pos a]
        simpa only [if_neg (Nat.not_lt.mpr low)] using pass

end GroupCutoff.Strategy.Sparse
