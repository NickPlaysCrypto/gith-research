import Methods
import Corners

/-! Ways to reuse the construction lemmas.
The first specializes the bounds proved in the adapted shift construction.
The other reductions work independently of the large numerical witnesses. -/
namespace LTS.Applications

section Crossings
open LTS.Corners.Shift Matrix
open scoped Matrix.Norms.L2Operator

/-- An explicit finite-size guarantee, before taking any limit. -/
theorem corner_bound {n : ℕ} (s : ℕ) (e : Word (2*s+1) ↪ Fin n) :
    IsStarNormal (full s e) ∧ (full s e).toBlocks₂₁ ≠ 0 ∧
    ((s+1 : ℕ) : ℝ) / Real.sqrt (↑(2*s+1 : ℕ)) ≤
      ‖(full s e).toBlocks₁₂‖ / ‖(full s e).toBlocks₂₁‖ :=
  ⟨normal _ _, Q4 s e, Methods.ratio_gap (large_corner s e) (small_corner s e)
    (norm_pos_iff.mpr (Q4 s e))⟩
end Crossings

open Finset

/-- There are at most k(p−1)+1 possible weights. A large single weight
class has a coordinate in each direction for every distinct pair. -/
theorem balanced_words (k p : ℕ) :
    ∃ z : ℕ, ∃ s : Finset (Fin k → Fin p),
      p^k / (k*(p-1)+1) ≤ s.card ∧
      (∀ a ∈ s, ∑ i, (a i).val = z) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (∃ i, a i < b i) ∧ (∃ j, b j < a j) := by
  classical
  let rank : (Fin k → Fin p) → Fin (k*(p-1)+1) := fun a =>
    ⟨∑ i, (a i).val, by
      have h := sum_le_sum (s := (univ : Finset (Fin k))) (f := fun i => (a i).val)
        (g := fun _ => p-1) (fun i _ => Nat.le_sub_one_of_lt (a i).isLt)
      simpa [Nat.lt_succ_iff] using h⟩
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card rank
    (n:=p^k / (k*(p-1)+1)) (by simp; exact Nat.mul_div_le _ _)
  let s := univ.filter fun a => rank a = z
  have weight (a) (ha : a ∈ s) : ∑ i, (a i).val = z.val :=
    congrArg Fin.val (mem_filter.mp ha).2
  have cross (a) (ha : a ∈ s) (b) (hb : b ∈ s) (hne : a ≠ b) : ∃ i, a i < b i := by
    by_contra h
    have le (i : Fin k) : b i ≤ a i := le_of_not_gt fun g => h ⟨i,g⟩
    obtain ⟨j, ne⟩ := Function.ne_iff.mp hne
    have lt : ∑ i, (b i).val < ∑ i, (a i).val :=
      sum_lt_sum (fun i _ => le i) ⟨j,mem_univ _,lt_of_le_of_ne (le j) (fun h => ne (Fin.ext h.symm))⟩
    rw [weight a ha, weight b hb] at lt
    exact lt_irrefl _ lt
  exact ⟨z.val, s, hz, weight, fun a ha b hb hne =>
    ⟨cross a ha b hb hne, cross b hb a ha (Ne.symm hne)⟩⟩

/-- Solve the corrections first. Choose one integer scale afterwards that
simultaneously preserves every comparison, including ties, on a finite set. -/
theorem stable_corrections {α : Type*} [Fintype α]
    (A : ℕ → ℕ → ℤ) (diag : ∀ i, A i i = 1) (target : ℕ → ℤ) (n : ℕ)
    (level : α → ℤ) (err : (ℕ → ℤ) → α → ℤ)
    (ties : ∀ u x y, level x = level y → err u x = err u y) :
    ∃ u : ℕ → ℤ, (∀ i < n, ∑ j ∈ range (i+1), A i j * u j = target i) ∧
    ∃ K : ℤ, 0 < K ∧ ∀ L ≥ K, ∀ x y,
      L*level x + err u x ≤ L*level y + err u y ↔ level x ≤ level y := by
  obtain ⟨u,hu⟩ := Methods.cancel_rows A diag target n
  let M := ∑ x, |err u x|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have bound (x : α) : |err u x| ≤ M :=
    single_le_sum (f := fun x => |err u x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  refine ⟨u,hu,2*M+1,by omega,fun L hL => Methods.preserve_levels level (err u) L ?_ (ties u)⟩
  intro x y
  have hx := (le_abs_self _).trans (bound x)
  have hy := (neg_le_abs _).trans (bound y)
  omega

/-
Partner argument adapted from @Krgrocon, proof of OEIS A321727.
https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6/proofs/oeis-a321727.lean
Apache-2.0, see NOTICE. The counting lemma below allows arbitrary finite prime sets.
-/
private theorem partner {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : p%3 = 1) (hs : (p+q+1).Prime) : q ≠ 2 ∧ (q = 3 ∨ q%3 = 2) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpodd := hp.eq_two_or_odd
  have hsodd := hs.eq_two_or_odd
  constructor
  · omega
  · by_cases h0 : q%3 = 0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    · right
      by_contra! he
      have h3 : 3 ∣ p+q+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h3
      omega

/-- Even a partial matching on class 1 requires enough class 2 primes.
No ordering of the primes or large prime-counting certificate is needed. -/
theorem prime_matching (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) (two : 2 ∈ P)
    (f : ℕ → ℕ)
    (inj : Set.InjOn f (↑(P.filter fun p => p%3 = 1) : Set ℕ))
    (ok : ∀ p ∈ P, p%3 = 1 → f p ∈ P ∧ Nat.Prime (p + f p + 1)) :
    (P.filter fun p => p%3 = 1).card ≤ (P.filter fun p => p%3 = 2).card := by
  have law (p : ℕ) (hp : p ∈ P.filter fun p => p%3 = 1) :
      f p ∈ P ∧ f p ≠ 2 ∧ (f p = 3 ∨ f p%3 = 2) := by
    obtain ⟨mem, rem⟩ := mem_filter.mp hp
    obtain ⟨out, sumPrime⟩ := ok p mem rem
    exact ⟨out, partner (prime p mem) (prime (f p) out) rem sumPrime⟩
  refine Methods.redirect _ _ f inj 3 2 (mem_filter.mpr ⟨two, by decide⟩)
    (fun p hp => (law p hp).2.1) ?_
  intro p hp
  obtain ⟨out, _, he | hr⟩ := law p hp
  · exact Or.inr he
  · exact Or.inl (mem_filter.mpr ⟨out,hr⟩)

end LTS.Applications
