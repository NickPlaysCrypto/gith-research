import Mathlib

namespace Invariant
open scoped BigOperators

def powerSum {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℤ) : ℤ := ∑ i, x i ^ k

theorem B1_lift {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℤ) :
    powerSum (2*k) x = powerSum 2 (fun i => x i ^ k) := by
  simp [powerSum, Nat.mul_comm 2 k, pow_mul]

theorem B1_recover {ι : Type*} [Fintype ι] (k : ℕ) (c : ℤ) :
    (∃ x : ι → ℤ, powerSum (2*k) x = c) ↔
    ∃ y : ι → ℤ, powerSum 2 y = c ∧ ∀ i, ∃ t : ℤ, y i = t^k := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (B1_lift k x).symm.trans hx, fun i => ⟨x i, rfl⟩⟩
  · rintro ⟨y, hy, hp⟩
    choose x hx using hp
    exact ⟨x, (B1_lift k x).trans ((congrArg (powerSum 2) (funext hx).symm).trans hy)⟩

theorem B2_tensor {ι κ : Type*} [Fintype ι] [Fintype κ] (k : ℕ)
    (x : ι → ℤ) (y : κ → ℤ) :
    powerSum k (fun p : ι × κ => x p.1 * y p.2) = powerSum k x * powerSum k y := by
  simp only [powerSum, Fintype.sum_prod_type, mul_pow, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem B2_tensorPower {ι : Type*} [Fintype ι] (k r : ℕ) (x : ι → ℤ) :
    powerSum k (fun a : Fin r → ι => ∏ j, x (a j)) = (powerSum k x)^r := by
  classical
  simpa [powerSum, Finset.prod_pow] using
    (Fintype.prod_sum (ι := Fin r) (κ := fun _ => ι) (fun _ i => x i ^ k)).symm

theorem B3_signed {ι : Type*} [Fintype ι] (e : ι ≃ ι) (s x : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    powerSum (2*k) (fun i => s i * x (e i)) = powerSum (2*k) x := by
  unfold powerSum
  calc
    _ = ∑ i, x (e i)^(2*k) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hs i with h | h <;> simp [h, pow_mul]
    _ = _ := e.sum_comp (fun i => x i ^ (2*k))

theorem B4_residue (x : ℤ) :
    (x : ZMod 16)^4 = if Even x then 0 else 1 := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    push_cast
    exact (show ∀ z : ZMod 16, (z+z)^4 = 0 by decide) _
  · obtain ⟨t, rfl⟩ := Int.not_even_iff_odd.mp h
    push_cast
    exact (show ∀ z : ZMod 16, (2*z+1)^4 = 1 by decide) _

theorem B4_oddCount {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    (powerSum 4 x : ZMod 16) =
      ((Finset.univ.filter (fun i => ¬ Even (x i))).card : ZMod 16) := by
  classical
  simp [powerSum, Int.cast_sum, Int.cast_pow, B4_residue, Finset.sum_boole,
    ← ite_not (Even _) (1 : ZMod 16) 0]

/-- One coordinate supported at the given index. -/
def spike {ι : Type*} [DecidableEq ι] (i : ι) (a : ℤ) (j : ι) : ℤ :=
  if j = i then a else 0

theorem fourth_spike {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (a : ℤ) :
    powerSum 4 (spike i a) = a^4 := by
  simp [powerSum, spike, apply_ite (fun t : ℤ => t^4)]

theorem fourth_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℤ)
    (h : powerSum 4 v = 1) : ∃ j, (v j = 1 ∨ v j = -1) ∧ v = spike j (v j) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    simp [powerSum, hz] at h
  unfold powerSum at h
  have bound : v j ^ 4 ≤ 1 := h ▸ Finset.single_le_sum (f := fun i => v i ^ 4)
    (fun i _ => by positivity) (Finset.mem_univ j)
  have hs : v j = 1 ∨ v j = -1 := by
    by_contra! bad
    rcases (show v j ≤ -2 ∨ 2 ≤ v j by omega) with hn | hp
    · have hh := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) (show (2:ℤ) ≤ -v j by omega) 4
      nlinarith
    · have hh := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) hp 4
      norm_num at hh
      omega
  refine ⟨j, hs, funext fun i => ?_⟩
  by_cases he : i = j
  · simp [spike, he]
  · rw [← Finset.univ.add_sum_erase (fun i => v i ^ 4) (Finset.mem_univ j)] at h
    have hz : ∑ i ∈ Finset.univ.erase j, v i ^ 4 = 0 := by
      have hj4 : v j ^ 4 = 1 := by rcases hs with p|p <;> norm_num [p]
      omega
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => v i ^ 4)
      (fun i _ => by positivity)).mp hz i (Finset.mem_erase.mpr ⟨he,Finset.mem_univ i⟩)
    simpa [spike, he] using (eq_zero_of_pow_eq_zero hh)

theorem C1_rigidity {n m : ℕ} (T : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ))
    (pres : ∀ x, powerSum 4 (T x) = powerSum 4 x) :
    ∃ (row : Fin n ↪ Fin m) (sign : Fin n → ℤ),
      (∀ i, sign i = 1 ∨ sign i = -1) ∧
      ∀ x, T x = ∑ i, spike (row i) (sign i * x i) := by
  classical
  let b := fun i : Fin n => spike i 1
  have hb (i : Fin n) : powerSum 4 (T (b i)) = 1 := by simp [pres, b, fourth_spike]
  choose row hs hc using fun i => fourth_one (T (b i)) (hb i)
  let sign := fun i => T (b i) (row i)
  have col (i) : T (b i) = spike (row i) (sign i) := hc i
  have inj : Function.Injective row := by
    intro i j he
    by_contra ne
    have hp := pres (b i + b j)
    have rhs : powerSum 4 (b i + b j) = 2 := by
      have point (a : Fin n) : (b i a + b j a)^4 = b i a + b j a := by
        by_cases hi : a = i
        · subst a
          simp [b, spike, ne]
        · by_cases hj : a = j <;> simp [b, spike, hi, hj, Ne.symm ne]
      simp only [powerSum, Pi.add_apply, point, Finset.sum_add_distrib]
      simp [b, spike]
    have lhs : T (b i + b j) = spike (row j) (sign i + sign j) := by
      rw [map_add, col i, col j, he]
      ext a
      by_cases ha : a = row j <;> simp [spike, ha]
    rw [rhs, lhs, fourth_spike] at hp
    rcases (show sign i = 1 ∨ sign i = -1 from hs i) with h|h <;>
      rcases (show sign j = 1 ∨ sign j = -1 from hs j) with g|g <;> norm_num [h,g] at hp
  refine ⟨⟨row,inj⟩, sign, hs, fun x => ?_⟩
  have expand : x = ∑ i, x i • b i := by
    ext j
    simp [Finset.sum_apply, b, spike, mul_ite]
  conv_lhs => rw [expand, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, col]
  ext j
  by_cases hj : j = row i <;> simp [spike, hj, mul_comm]
end Invariant
