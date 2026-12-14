import Mathlib

/- Private companion to the Goh loss note. The divisibility score is an arithmetic
   model. The bridge from actual product sets is proved in the written draft only.
   The period criterion generalizes the internal Sharp.lean proof. -/
namespace GohLoss

section Period
variable {α : Type*} {f : ℕ → α} {a b : ℕ}

/-- One-sided sequences whose counting formula starts after a finite prefix. -/
def RepeatFrom (start : ℕ) (f : ℕ → α) (k : ℕ) : Prop :=
  ∀ x, start ≤ x → f (x+k) = f x

variable {start : ℕ}
lemma RepeatFrom.sub (ha : RepeatFrom start f a) (hb : RepeatFrom start f b) (h : b ≤ a) :
    RepeatFrom start f (a-b) := by
  intro x hx
  have hi := hb (x+(a-b)) (by omega)
  rw [show x + (a-b) + b = x+a by omega] at hi
  exact hi.symm.trans (ha x hx)

lemma RepeatFrom.mul (ha : RepeatFrom start f a) (m : ℕ) :
    RepeatFrom start f (a*m) := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (ha (x+a*m) (by omega)).trans (ih x hx)

lemma least_dvd (pos : 0 < a) (ha : RepeatFrom start f a)
    (least : ∀ m, 0 < m → RepeatFrom start f m → a ≤ m)
    (k : ℕ) (hk : RepeatFrom start f k) : a ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp [hz]
    have le := least k (by omega) hk
    have sub := ih (k-a) (by omega) (hk.sub ha le)
    simpa [Nat.sub_add_cancel le] using dvd_add sub (dvd_refl a)

/-- A separate pair of unequal values suffices for each prime. Their locations
    may differ by ANY multiple of P/p, and may depend on the prime. -/
theorem exact_period {P : ℕ} (positive : 0 < P) (period : RepeatFrom start f P)
    (witness : ∀ p : ℕ, p.Prime → p ∣ P →
      ∃ x m : ℕ, start ≤ x ∧ f (x + P / p * m) ≠ f x)
    (k : ℕ) : RepeatFrom start f k ↔ P ∣ k := by
  classical
  refine ⟨fun hk => ?_, ?_⟩
  · have ex : ∃ m, 0 < m ∧ RepeatFrom start f m := ⟨P, positive, period⟩
    let a := Nat.find ex
    have spec : 0 < a ∧ RepeatFrom start f a := Nat.find_spec ex
    have least : ∀ m, 0 < m → RepeatFrom start f m → a ≤ m :=
      fun m h e => Nat.find_min' ex ⟨h,e⟩
    have dg := least_dvd spec.1 spec.2 least P period
    have dk := least_dvd spec.1 spec.2 least k hk
    suffices P / a = 1 by
      have ea := Nat.div_mul_cancel dg
      rw [this, one_mul] at ea
      exact ea ▸ dk
    by_contra ne
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd ne
    have pd := hp'.trans (Nat.div_dvd_of_dvd dg)
    have div : a ∣ P / p := by
      rw [Nat.dvd_div_iff_mul_dvd pd, Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd dg).mp hp'
    obtain ⟨l,hl⟩ := div
    obtain ⟨x,m,hx,hw⟩ := witness p hp pd
    apply hw
    rw [hl]
    exact ((spec.2.mul l).mul m) x hx
  · rintro ⟨m,rfl⟩
    exact period.mul m
end Period

section Score
open Finset

def cost (r : ℕ) : ℤ := 2^r - 1 - (r : ℤ)

lemma cost_step (r : ℕ) : cost (r+1) - cost r = (2:ℤ)^r - 1 := by
  simp only [cost, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro r
  have h : (1:ℤ) ≤ 2^r := one_le_pow₀ (by decide)
  linarith [cost_step r]

def row (N q i : ℕ) : Finset ℕ :=
  (Ioo i N).filter (fun j => j ∣ q*i*N)

def score (N q : ℕ) : ℤ :=
  (2:ℤ)^(N-1) - (N:ℤ)*(N+1:ℕ) - 1 -
    ∑ i ∈ Ico 1 N, cost (row N q i).card

/-- Multiplying the sampled time cannot increase the predicted loss. -/
theorem score_antitone {q r : ℕ} (h : q ∣ r) (N : ℕ) : score N r ≤ score N q := by
  apply sub_le_sub_left
  apply sum_le_sum
  intro i _
  apply cost_mono
  apply card_le_card
  intro j hj
  obtain ⟨hmem,hd⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hmem, hd.trans (mul_dvd_mul_right (mul_dvd_mul_right h i) N)⟩

theorem score_max (N q : ℕ) : score N q ≤ score N 1 :=
  score_antitone (one_dvd _) N

/-- For a prime last index, there is no penalty in the first sample. -/
theorem prime_score {N : ℕ} (h : N.Prime) :
    score N 1 = (2:ℤ)^(N-1) - (N:ℤ)*(N+1:ℕ) - 1 := by
  unfold score
  suffices (∑ i ∈ Ico 1 N, cost (row N 1 i).card) = 0 by rw [this, sub_zero]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_Ico.mp hi
  have empty : row N 1 i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
    obtain ⟨lt,lt'⟩ := mem_Ioo.mp hj1
    have cop : Nat.Coprime N j := h.coprime_iff_not_dvd.mpr
      (fun hd => (not_le.mpr lt') (Nat.le_of_dvd (by omega) hd))
    rw [one_mul] at hj2
    have d : j ∣ i := cop.symm.dvd_of_dvd_mul_right hj2
    exact (not_le.mpr lt) (Nat.le_of_dvd (by omega) d)
  simp [empty,cost]

/-- Full rows occur exactly at the lowest value of the arithmetic score.
    Only the first row must be checked for completeness. -/
theorem score_min_iff {N q : ℕ} (hN : 4 ≤ N) :
    score N q = score N 0 ↔ ∀ j ∈ Ioo 1 N, j ∣ q*N := by
  have row_zero (i : ℕ) : row N 0 i = Ioo i N := by simp [row]
  constructor
  · intro h
    by_contra bad
    push Not at bad
    obtain ⟨j,hj,hd⟩ := bad
    have smaller : row N q 1 ⊂ Ioo 1 N := by
      refine ⟨filter_subset _ _, fun he => hd ?_⟩
      simpa using (mem_filter.mp (he hj)).2
    have strict : cost (row N q 1).card < cost (row N 0 1).card := by
      rw [row_zero]
      have hc := card_lt_card smaller
      have hf : (Ioo 1 N).card = N - 2 := by rw [Nat.card_Ioo]; omega
      rw [hf] at hc ⊢
      apply lt_of_le_of_lt (cost_mono (show (row N q 1).card ≤ N-3 by omega))
      have hp : (1:ℤ) < 2^(N-3) := one_lt_pow₀ (by decide) (by omega)
      rw [show N-2 = N-3+1 by omega]
      linarith [cost_step (N-3)]
    have lt : (∑ i ∈ Ico 1 N, cost (row N q i).card) <
        ∑ i ∈ Ico 1 N, cost (row N 0 i).card := by
      apply sum_lt_sum
      · intro i _
        rw [row_zero]
        exact cost_mono (card_le_card (filter_subset _ _))
      · exact ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩,strict⟩
    unfold score at h
    exact (ne_of_lt lt) (by linarith)
  · intro hall
    unfold score
    congr 1
    apply sum_congr rfl
    intro i hi
    have hle := (mem_Ico.mp hi).1
    have he : row N q i = Ioo i N := by
      apply filter_true_of_mem
      intro j hj
      obtain ⟨hij,hjN⟩ := mem_Ioo.mp hj
      rw [mul_right_comm q i N]
      exact dvd_mul_of_dvd_left (hall j (mem_Ioo.mpr ⟨by omega,hjN⟩)) i
    rw [he,row_zero]

/-- A numerical period criterion for the sampled score sequence. -/
theorem score_period {N k : ℕ} (hN : 4 ≤ N) :
    RepeatFrom 0 (score N) k ↔ ∀ j ∈ Ioo 1 N, j ∣ k*N := by
  constructor
  · intro hp
    exact (score_min_iff hN).mp (by simpa using hp 0 (by decide))
  · intro h q _
    unfold score
    congr 1
    apply sum_congr rfl
    intro i hi
    have hle := (mem_Ico.mp hi).1
    have he : row N (q+k) i = row N q i := by
      unfold row
      apply filter_congr
      intro j hj
      obtain ⟨hij,hjN⟩ := mem_Ioo.mp hj
      have hd : j ∣ k*i*N := by
        rw [mul_right_comm k i N]
        exact dvd_mul_of_dvd_left (h j (mem_Ioo.mpr ⟨by omega,hjN⟩)) i
      rw [add_mul,add_mul]
      exact (Nat.dvd_add_iff_left hd).symm
    rw [he]

theorem score_eight : score 7 1 = 7 := by decide +kernel
theorem score_nine : score 8 1 = 53 := by decide +kernel
theorem score_sixteen : score 15 1 = 16117 := by decide +kernel
end Score

end GohLoss
