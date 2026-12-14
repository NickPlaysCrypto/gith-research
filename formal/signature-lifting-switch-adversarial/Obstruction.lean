import H1Methods.Switch.Amplify
import H1Methods.Switch.Higman

/- Algebraic steps for the plateau obstruction. The compiler wiring, path membership,
   and the bit construction are separate written and computational obligations. -/
namespace Switch.Obstruction
open Switch.Amplify Equiv

variable {G : Type*} [Group G]

theorem transition {x y z w r : G} (hx : x * r = z) (hy : y * r = w) :
    x * y⁻¹ = z * w⁻¹ := by
  rw [← hx, ← hy]
  simp [mul_assoc]

theorem junction (a b c : G) :
    (a * b⁻¹) * (b * c⁻¹) * (c * a⁻¹) = 1 := by
  simp [mul_assoc]

theorem slot {a prev b d c : G} (hs : a*b*c = 1) (ht : prev*d*c = 1) :
    a = prev * (d * b⁻¹) := by
  have h : a*b = prev*d := mul_right_cancel (hs.trans ht.symm)
  rw [← mul_assoc, ← h]
  simp

theorem privateLink {a b r s : G} (ha : a = b * r) (hb : b = a * s) :
    s = r⁻¹ := by
  have h : b * (r*s) = b * 1 := by rw [← mul_assoc, ← ha, ← hb, mul_one]
  have ht := mul_left_cancel h
  rw [← one_mul s, ← inv_mul_cancel r, mul_assoc, ht, mul_one]

theorem finiteLetter [Finite G] {a b c d x t : G}
    (hab : a * b * a⁻¹ = b*b) (hbc : b * c * b⁻¹ = c*c)
    (hcd : c * d * c⁻¹ = d*d) (hda : d * a * d⁻¹ = a*a)
    (hx : t⁻¹ * x * t = a) : x = 1 := by
  have ha := (Switch.Higman.finite_trivial hab hbc hcd hda).1
  apply mul_left_cancel (a := t⁻¹)
  apply mul_right_cancel (b := t)
  simpa [ha] using hx

theorem prefixConstant {H q : ℕ → G} {n : ℕ}
    (step : ∀ i, i < n → H (i+1) = H i * q i)
    (kill : ∀ i, i < n → q i = 1) (j : ℕ) (hj : j ≤ n) : H j = H 0 := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [step i hj, kill i hj, mul_one, ih (Nat.le_of_succ_le hj)]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Observed spokes are (x,1) and (y,1), repaired spokes are (a,b) and (c,d).
    The repaired permutations need not commute. -/
theorem fourSpokes (x y a b c d : Perm α) (flat : a*b⁻¹ = c*d⁻¹) :
    hamming x y ≤ hamming x a + hamming 1 b + hamming y c + hamming 1 d := by
  have h : hamming a c = hamming b d := by
    have g := hamming_left (a*b⁻¹) b d
    have eq : (a*b⁻¹)*d = c := by rw [flat]; simp
    rw [eq] at g
    simpa using g
  have ac := hamming_tri a c y
  have bd := hamming_tri b 1 d
  rw [h, hamming_symm c y] at ac
  rw [hamming_symm b 1] at bd
  linarith only [ac, bd, hamming_tri x a y]

theorem quarter (x y a b c d : Perm α) (flat : a*b⁻¹ = c*d⁻¹)
    (far : hamming x y = 1) {r : ℝ}
    (ha : hamming x a ≤ r) (hb : hamming 1 b ≤ r)
    (hc : hamming y c ≤ r) (hd : hamming 1 d ≤ r) : 1/4 ≤ r := by
  linarith only [fourSpokes x y a b c d flat, far, ha, hb, hc, hd]

theorem total {ι : Type*} [Fintype ι] (x y a b c d : ι → Perm α)
    (flat : ∀ i, a i * (b i)⁻¹ = c i * (d i)⁻¹)
    (far : ∀ i, hamming (x i) (y i) = 1) :
    (Fintype.card ι : ℝ) ≤ ∑ i, (hamming (x i) (a i) + hamming 1 (b i) +
      hamming (y i) (c i) + hamming 1 (d i)) := by
  calc
    (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← far i]
        exact fourSpokes _ _ _ _ _ _ (flat i)

/-- The repaired transition forces agreement of the two A-spokes wherever
    the repaired B-spokes agree. Used pointwise even across different degrees. -/
theorem pointwise {β : Type*} (a b c d : Perm β) (flat : a*b⁻¹ = c*d⁻¹)
    (i : β) (eq : b i = d i) : a i = c i := by
  calc
    a i = (a*b⁻¹) (b i) := by simp
    _ = (c*d⁻¹) (d i) := by rw [flat, eq]
    _ = c i := by simp

/-- Agreement sets on a common ambient domain. A missing index is counted
    as an error on every edge. -/
theorem agreementBound {U : Type*} [Fintype U] (P Q R S : Finset U)
    (miss : ∀ i, i ∈ P → i ∈ Q → i ∈ R → i ∈ S → False) :
    P.card + Q.card + R.card + S.card ≤ 3 * Fintype.card U := by
  classical
  have h : ∀ i : U, (if i ∈ P then 1 else 0 : ℕ) +
      (if i ∈ Q then 1 else 0) + (if i ∈ R then 1 else 0) +
      (if i ∈ S then 1 else 0) ≤ 3 := by
    intro i
    have hm := miss i
    split_ifs <;> first | decide | solve_by_elim
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa [Finset.sum_add_distrib, Finset.sum_boole, Nat.mul_comm] using ht

end Switch.Obstruction
