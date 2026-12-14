import Incidence

open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {F G : Finset (Items n)} {a b h : ℕ}

/-- Weight is measured in units of binary capacity. A certificate may be
reused in different branches. It never contributes twice to the same node. -/
inductive Cert : Finset (Items n) → ℕ → Prop
  | count (F : Finset (Items n)) : Cert F F.card
  | fibre {F Y : Finset (Items n)} {A : Items n} {q : ℕ} {w : Items n → ℕ} (c : Robust F A Y q w) : Cert F (2^q * ∑ y ∈ Y, w y)
  | restrict {F G : Finset (Items n)} {a b : ℕ} (sub : G ⊆ F) (small : b ≤ a) (proof : Cert G a) : Cert F b
  | query {F : Finset (Items n)} {a : ℕ} (nontrivial : 1 < F.card)
      (u v : Items n → ℕ)
      (left : ∀ Q, Cert (F.filter fun X => Disjoint X Q) (u Q))
      (right : ∀ Q, Cert (F.filter fun X => ¬ Disjoint X Q) (v Q))
      (cover : ∀ Q, a ≤ 2 * max (u Q) (v Q)) : Cert F a

theorem sound (proof : Cert F a) (s : Strategy n) (ok : solves s F) : a ≤ 2^s.height := by
  induction proof generalizing s with
  | count => exact family_capacity _ _ ok
  | fibre c => exact robust_bound _ ok c
  | restrict sub small _ ih => exact small.trans (ih _ fun x h => ok x (sub h))
  | query nt u v _ _ cover il ir =>
    cases s with
    | leaf X =>
      have cap := family_capacity (leaf X) _ ok
      simp only [height,pow_zero] at cap
      omega
    | test Q l r =>
      obtain ⟨left,right⟩ := children ok
      have hu := il Q l left
      have hv := ir Q r right
      rw [height,pow_succ']
      exact (cover Q).trans (Nat.mul_le_mul_left _ (max_le
        (hu.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
        (hv.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))))

theorem rank_cert (K : Type) [Field K] {A U : Items n} {d : ℕ} {Y : Finset (Items n)}
    {ps : List (Items n)} (au : A ⊆ U) (ok : ∀ y ∈ Y, eligible A U d ps y) (q : ℕ) :
    Cert (family U d ps) (2^q * ∑ y ∈ Y, load A d q (price K A ps) y) :=
  .fibre (rank_robust K au ok q)

/-- Follow a single input from the root. At every split charge the discarded
sibling its own independent certificate. The rest of the path uses the other child. -/
def spine (bound : Finset (Items n) → ℕ) (X : Items n) :
    Strategy n → Finset (Items n) → ℕ
  | .leaf _, F => bound F
  | .test Q l r, F =>
    let L := F.filter fun Z => Disjoint Z Q
    let R := F.filter fun Z => ¬ Disjoint Z Q
    max (bound F) (2 * if Disjoint X Q then max (spine bound X l L) (bound R)
                     else max (bound L) (spine bound X r R))

theorem path_bound (bound : Finset (Items n) → ℕ) (valid : ∀ D, Cert D (bound D))
    (X : Items n) (s : Strategy n) (ok : solves s F) :
    spine bound X s F ≤ 2^s.height := by
  induction s generalizing F with
  | leaf a => exact sound (valid F) _ ok
  | test Q l r il ir =>
    obtain ⟨left,right⟩ := children ok
    rw [spine]
    refine max_le (sound (valid F) _ ok) ?_
    have lo : (2:ℕ)^l.height ≤ 2^max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have hi : (2:ℕ)^r.height ≤ 2^max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right ..)
    rw [height,pow_succ']
    apply Nat.mul_le_mul_left
    split
    · exact max_le ((il left).trans lo) ((sound (valid _) _ right).trans hi)
    · exact max_le ((sound (valid _) _ left).trans lo) ((ir right).trans hi)

/-- A witness with weight strictly above the available capacity rules out
all correct trees up to that height. -/
theorem exclude (proof : Cert F a) (over : 2^h < a)
    (s : Strategy n) (ok : solves s F) : h < s.height := by
  by_contra! small
  exact (Nat.not_lt_of_ge ((sound proof s ok).trans (Nat.pow_le_pow_right (by decide) small))) over

end GroupCutoff.Strategy.Global
