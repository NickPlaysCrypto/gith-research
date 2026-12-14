import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Basic

namespace GroupCutoff

/-- A leaf identifies a subset. A test branches on whether its pool hits the positives. -/
inductive Strategy (n : ℕ)
  | leaf (guess : Finset (Fin n))
  | test (pool : Finset (Fin n)) (negative positive : Strategy n)

namespace Strategy

def result {n : ℕ} (s : Strategy n) (positives : Finset (Fin n)) : Finset (Fin n) :=
  match s with
  | .leaf guess => guess
  | .test pool no yes =>
    if Disjoint positives pool then no.result positives else yes.result positives

def height {n : ℕ} : Strategy n → ℕ
  | .leaf _ => 0
  | .test _ no yes => max no.height yes.height + 1

def answers {n : ℕ} : Strategy n → Finset (Finset (Fin n))
  | .leaf guess => {guess}
  | .test _ no yes => no.answers ∪ yes.answers

theorem result_mem {n : ℕ} (s : Strategy n) (x : Finset (Fin n)) : s.result x ∈ s.answers := by
  induction s with
  | leaf => simp [result, answers]
  | test pool no yes ihno ihyes =>
    by_cases h : Disjoint x pool <;> simp_all [result, answers]

theorem answer_capacity {n : ℕ} (s : Strategy n) : s.answers.card ≤ 2 ^ s.height := by
  induction s with
  | leaf => simp [answers, height]
  | test pool no yes hn hy =>
    let h := max no.height yes.height
    have a : 2 ^ no.height ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have b : 2 ^ yes.height ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide) (le_max_right ..)
    change (no.answers ∪ yes.answers).card ≤ 2 ^ (h+1)
    calc
      _ ≤ no.answers.card + yes.answers.card := Finset.card_union_le ..
      _ ≤ 2 ^ h + 2 ^ h := Nat.add_le_add (hn.trans a) (hy.trans b)
      _ = _ := by rw [pow_succ]; omega

theorem family_capacity {n : ℕ} (s : Strategy n) (family : Finset (Finset (Fin n)))
    (correct : ∀ x ∈ family, s.result x = x) : family.card ≤ 2 ^ s.height := by
  apply le_trans _ (answer_capacity s)
  apply Finset.card_le_card
  intro x hx
  simpa only [correct x hx] using result_mem s x

/-- No branch with h tests left can contain more than 2^h hypotheses. -/
theorem first_pool_capacity {n : ℕ} (pool : Finset (Fin n)) (no yes : Strategy n)
    (family : Finset (Finset (Fin n))) (h : ℕ)
    (heightNo : no.height ≤ h) (heightYes : yes.height ≤ h)
    (correct : ∀ x ∈ family, (Strategy.test pool no yes).result x = x) :
    (family.filter (fun x => Disjoint x pool)).card ≤ 2^h ∧
    (family.filter (fun x => ¬ Disjoint x pool)).card ≤ 2^h := by
  classical
  constructor
  · apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) heightNo)
    apply family_capacity
    intro x hx
    obtain ⟨mem, disj⟩ := Finset.mem_filter.mp hx
    simpa [result, disj] using correct x mem
  · apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) heightYes)
    apply family_capacity
    intro x hx
    obtain ⟨mem, hits⟩ := Finset.mem_filter.mp hx
    simpa [result, hits] using correct x mem

/-- A bound on all decision trees with at most the indicated worst-case depth.
    This predicate asserts the lower bound. Testing n-1 singleton items gives the upper bound. -/
def RequiresIndividual (d n : ℕ) : Prop :=
  ∀ s : Strategy n, (∀ x : Finset (Fin n), x.card = d → s.result x = x) → n-1 ≤ s.height

/-- An arithmetic bridge from the two cited literature ranges, expressed explicitly
    as hypotheses about genuine strategies. It does not formalize either paper. -/
theorem uniform_from_literature
    (duHwang : ∀ d n : ℕ, 0 < d → d < n → 8*n ≤ 21*d → RequiresIndividual d n)
    (leuLinWeng : ∀ d n : ℕ, 193 ≤ d → d < n → 16*n ≤ 43*d → RequiresIndividual d n) :
    21*2000 < 8*5251 ∧
    ∀ d n : ℕ, 0 < d → d < n → 2000*n ≤ 5251*d → RequiresIndividual d n := by
  constructor
  · decide
  · intro d n hd hn hratio
    by_cases small : d < 193
    · apply duHwang d n hd hn
      omega
    · apply leuLinWeng d n (by omega) hn
      omega

/-- Assemble the finite region targeted by the exhaustive computation with the
    published large-d theorem. Both inputs are explicit, rather than axioms. -/
theorem cutoff_from_finite_region
    (finiteRegion : ∀ d n : ℕ, 0 < d → d < 193 → d < n → 16*n ≤ 43*d →
      RequiresIndividual d n)
    (largeRegion : ∀ d n : ℕ, 193 ≤ d → d < n → 16*n ≤ 43*d →
      RequiresIndividual d n) :
    ∀ d n : ℕ, 0 < d → d < n → 16*n ≤ 43*d → RequiresIndividual d n := by
  intro d n hd hn h
  by_cases small : d < 193
  · exact finiteRegion d n hd small hn h
  · exact largeRegion d n (by omega) hn (by omega)

end Strategy
end GroupCutoff

#print axioms GroupCutoff.Strategy.family_capacity
#print axioms GroupCutoff.Strategy.uniform_from_literature

#print axioms GroupCutoff.Strategy.first_pool_capacity
#print axioms GroupCutoff.Strategy.cutoff_from_finite_region
