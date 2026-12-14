import Caps

/-! Exact mean accounting for the prefix and a uniform fallback estimate. -/
noncomputable section
namespace CountCost
open Finset CountCaps CountFactory CountLaw CountBlocks Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] {N : ℕ}

def prefixCost (N : ℕ) (x : I → ℝ) :=
  ∑ i, (1 + x i) * ∑ r ∈ range N, ht x i ^ r

def overflow (N : ℕ) (p : I → ℝ) :=
  ∑ c : I → Fin (N+1), if ∃ i, (c i).val = N then prior c p else 0

def mean (N M : ℕ) (x : I → ℝ) (D : ℝ) :=
  prefixCost N x + overflow N (ht x) * (2 * M / D)

theorem costBound (N : ℕ) (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    prefixCost N x ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) := by
  have hp := (htBound x hx).1
  calc
    _ ≤ ∑ _ : I, (1 + 2 / Real.sqrt 3) := by
      apply sum_le_sum
      intro i _
      have h := hasSum_geometric_of_lt_one (hp i).1 (hp i).2
      have le := h.summable.sum_le_tsum (range N) (fun r _ => pow_nonneg (hp i).1 r)
      rw [h.tsum_eq] at le
      refine (mul_le_mul_of_nonneg_left le (show 0 ≤ 1+x i by linarith [(hx i).1])).trans ?_
      rw [← div_eq_mul_inv]
      exact paired_budget (x i)
    _ = _ := by simp [mul_add]

theorem prefixMass (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) :
    prior c p = ∏ i, (p i ^ (c i).val * if (c i).val = N then 1 else (1 - p i)) := by
  unfold prior stop cylinder
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold tailTerm
  split
  · have h := (sub_pos.mpr (hp i).2).ne'
    field_simp
  · ring

theorem noHit (N : ℕ) (p : I → ℝ) (hp : Good p) :
    (∑ c : I → Fin (N+1), if ∃ i, (c i).val = N then 0 else prior c p) =
      ∏ i, (1 - p i ^ N) := by
  let f : I → Fin (N+1) → ℝ := fun i c => if c.val = N then 0 else p i ^ c.val * (1-p i)
  have row (i : I) : ∑ c, f i c = 1 - p i ^ N := by
    rw [Fin.sum_univ_castSucc]
    have e (j : Fin N) : f i j.castSucc = p i ^ j.val * (1-p i) := by
      simp [f, Nat.ne_of_lt j.isLt]
    simp_rw [e, ← sum_mul, Fin.sum_univ_eq_sum_range (fun j => p i ^ j)]
    simp only [f, Fin.val_last, if_true, add_zero]
    linear_combination -geom_sum_mul (p i) N
  simp_rw [← row]
  rw [Fintype.prod_sum f]
  apply sum_congr rfl
  intro c _
  split_ifs with hh
  · obtain ⟨i,hi⟩ := hh
    exact (prod_eq_zero (mem_univ i) (by simp [f, hi])).symm
  · rw [prefixMass _ _ hp]
    apply prod_congr rfl
    intro i _
    have hi : (c i).val ≠ N := fun h => hh ⟨i,h⟩
    simp [f, hi]

theorem overflowBound (N : ℕ) (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ overflow N (ht x) ∧ overflow N (ht x) ≤ Fintype.card I * (1/4 : ℝ)^N := by
  obtain ⟨hp,hq⟩ := htBound x hx
  have h := noHit N (ht x) hp
  have e : overflow N (ht x) + (∏ i, (1-ht x i ^ N)) = 1 := by
    rw [← h, overflow, ← sum_add_distrib, ← priorTotal N (ht x) hp]
    apply sum_congr rfl
    intro c _
    split <;> simp
  have hi : ∏ i, (1-ht x i ^ N) ≤ 1 := prod_le_one
    (fun i _ => sub_nonneg.mpr (pow_le_one₀ (hp i).1 (hp i).2.le))
    (fun i _ => sub_le_self _ (pow_nonneg (hp i).1 _))
  have lo := accept_lower univ (ht x) (fun i _ => ⟨(hp i).1,hq i⟩) N
  rw [card_univ] at lo
  constructor <;> linarith

theorem uniform (A B : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (x : I → ℝ) (_ : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
      (M : ℕ) (_ : M ≤ A+B*N) (D : ℝ) (_ : δ ≤ D),
      mean N M x D ≤ Fintype.card I * (1 + 2 / Real.sqrt 3) + ε := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have h : Tendsto (fun n : ℕ =>
      (Fintype.card I : ℝ) * (1/4)^n * (2 * ((A:ℝ) + B*n) / δ)) atTop (𝓝 0) := by
    convert (((h0.const_mul (A:ℝ)).add (h1.const_mul (B:ℝ))).const_mul
      (2 * Fintype.card I / δ)) using 1
    · ext n; ring
    · simp
  obtain ⟨N,hN⟩ := (h.eventually (gt_mem_nhds he)).exists
  refine ⟨N, ?_⟩
  intro x hx M hM D hD
  have ho := overflowBound N x hx
  refine add_le_add (costBound N x hx) (le_trans ?_ (le_of_lt hN))
  have hd : 0 < D := hδ.trans_le hD
  apply mul_le_mul ho.2 _ (by positivity) (by positivity)
  exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hM) hδ hD

end CountCost
