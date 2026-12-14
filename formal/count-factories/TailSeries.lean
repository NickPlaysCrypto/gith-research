import Recurrence

/-! An elementary rational-support theorem for a single raw HT parameter.
Factor both endpoints to keep the degrees of every shifted tail bounded. -/
noncomputable section
namespace CountTail
open CountRecurrence Finset Polynomial
open scoped Classical Polynomial

def z (x : ℝ) := x*(1-x)
def Z : ℝ[X] := X * (1-X)

def tail (s : Set ℕ) (k : ℕ) (x : ℝ) := ∑' n : ℕ, ind s (k+n) * z x ^ n

theorem rangeZ {x : ℝ} (h : x ∈ Set.Ioo (0:ℝ) 1) : 0 < z x ∧ z x ≤ 1/4 :=
  ⟨mul_pos h.1 (sub_pos.mpr h.2), by unfold z; nlinarith [sq_nonneg (x-1/2)]⟩

theorem bounded (s : Set ℕ) (k : ℕ) {x : ℝ} (h : x ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ tail s k x ∧ tail s k x ≤ 2 ∧
      tail s k x = ind s k + z x * tail s (k+1) x := by
  obtain ⟨px,ux⟩ := rangeZ h
  have geom := hasSum_geometric_of_lt_one px.le (show z x < 1 by linarith)
  let f := fun n => ind s (k+n) * z x ^ n
  have pos (n) : 0 ≤ f n := by unfold f ind; split <;> positivity
  have upper (n) : f n ≤ z x ^ n := by unfold f ind; split <;> simp [pow_nonneg px.le]
  have hf := Summable.of_nonneg_of_le pos upper geom.summable
  refine ⟨tsum_nonneg pos, ?_, ?_⟩
  · refine (hf.tsum_le_tsum upper geom.summable).trans ?_
    rw [geom.tsum_eq, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  · change ∑' n, f n = _
    rw [hf.tsum_eq_zero_add]
    have e : f 0 = ind s k := by simp [f]
    rw [e,tail, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    unfold f
    rw [show k+(n+1) = k+1+n by omega,pow_succ]
    ring

theorem evalZ (x : ℝ) : Z.eval x = z x := by simp [Z,z]

theorem degZ : Z.natDegree = 2 := by
  have he : Z = -(X * (X - C (1:ℝ))) := by simp [Z]; ring
  rw [he,natDegree_neg, natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,
    natDegree_X_sub_C]

theorem Zne : Z ≠ 0 := by
  intro h
  have := degZ
  simp [h] at this

theorem twoRoots (P : ℝ[X]) (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) :
    ∃ Q : ℝ[X], P = Z * Q := by
  obtain ⟨R,he⟩ := (dvd_iff_isRoot (a := (0:ℝ)) (p := P)).mpr h0
  simp only [map_zero, sub_zero] at he
  rw [he, eval_mul, eval_X, one_mul] at h1
  obtain ⟨S,hs⟩ := (dvd_iff_isRoot (a := (1:ℝ)) (p := R)).mpr h1
  refine ⟨-S,?_⟩
  rw [he,hs,Z,map_one]
  ring

def Represents (s : Set ℕ) (Q P : ℝ[X]) (n : ℕ) :=
  ∀ x ∈ Set.Ioo (0:ℝ) 1, P.eval x = Q.eval x * tail s n x

theorem shift {s : Set ℕ} {Q P : ℝ[X]} {n : ℕ} (h : Represents s Q P n) :
    ∃ R : ℝ[X], Represents s Q R (n+1) ∧ P - Q * C (ind s n) = Z * R := by
  let U := P - Q * C (ind s n)
  have e (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      U.eval x = z x * (Q.eval x * tail s (n+1) x) := by
    unfold U
    rw [eval_sub, eval_mul, eval_C, h x hx, (bounded s n hx).2.2]
    ring
  let E := {x : ℝ | |U.eval x| ≤ |Z.eval x| * (|Q.eval x| * 2)}
  have closed : IsClosed E := isClosed_le U.continuous.abs
    (Z.continuous.abs.mul (Q.continuous.abs.mul continuous_const))
  have sub : Set.Ioo (0:ℝ) 1 ⊆ E := by
    intro x hx
    have hd := bounded s (n+1) hx
    change |U.eval x| ≤ _
    rw [e x hx,evalZ,abs_mul,abs_mul,abs_of_nonneg hd.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2.1 (abs_nonneg _))
      (abs_nonneg _)
  have all := closure_minimal sub closed
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  have h0 : U.eval 0 = 0 := by
    simpa [E,evalZ,z] using all (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
  have h1 : U.eval 1 = 0 := by
    simpa [E,evalZ,z] using all (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
  obtain ⟨R,hr⟩ := twoRoots U h0 h1
  refine ⟨R,?_,hr⟩
  intro x hx
  have eq := e x hx
  rw [hr,eval_mul,evalZ] at eq
  exact mul_left_cancel₀ (rangeZ hx).1.ne' eq

theorem allShifts {s : Set ℕ} {Q P : ℝ[X]} (h : Represents s Q P 0) (n : ℕ) :
    ∃ R : ℝ[X], Represents s Q R n ∧ R.natDegree ≤ max P.natDegree Q.natDegree := by
  induction n with
  | zero => exact ⟨P,h,le_max_left _ _⟩
  | succ n ih =>
    obtain ⟨A,ha,da⟩ := ih
    obtain ⟨R,hr,e⟩ := shift ha
    refine ⟨R,hr,?_⟩
    by_cases hz : R = 0
    · simp [hz]
    have dd := natDegree_sub_le A (Q * C (ind s n))
    have le := natDegree_mul_le (p := Q) (q := C (ind s n))
    rw [natDegree_C, add_zero] at le
    rw [e,natDegree_mul Zne hz,degZ] at dd
    omega

theorem samePrefix {s : Set ℕ} {Q : ℝ[X]} (d : ℕ) (n m : ℕ) (P R : ℝ[X])
    (h : Represents s Q P n) (k : Represents s Q R m)
    (hp : ∀ i < d, ind s (n+i) = ind s (m+i)) :
    P = R ∨ 2*d ≤ (P-R).natDegree := by
  induction d generalizing n m P R with
  | zero => exact Or.inr (by simp)
  | succ d ih =>
    obtain ⟨P',h',ep⟩ := shift h
    obtain ⟨R',k',er⟩ := shift k
    have e : P-R = Z*(P'-R') := by
      rw [mul_sub, ← ep, ← er, show ind s n = ind s m from hp 0 (by omega)]
      ring
    have pairs (i : ℕ) (hi : i < d) : ind s (n+1+i) = ind s (m+1+i) := by
      rw [add_assoc, add_assoc]
      exact hp _ (by omega)
    rcases ih _ _ _ _ h' k' pairs with he|le
    · left; exact sub_eq_zero.mp (by rw [e,he,sub_self,mul_zero])
    · by_cases he : P' = R'
      · left; exact sub_eq_zero.mp (by rw [e,he,sub_self,mul_zero])
      right
      rw [e,natDegree_mul Zne (sub_ne_zero.mpr he),degZ]
      omega

theorem fairUnique (s : Set ℕ) (i j : ℕ) (e : tail s i (1/2) = tail s j (1/2)) :
    i ∈ s ↔ j ∈ s := by
  have h : (1:ℝ)/2 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [(bounded s i h).2.2, (bounded s j h).2.2] at e
  have a := bounded s (i+1) h
  have b := bounded s (j+1) h
  unfold ind z at e
  split_ifs at e <;> first | tauto | linarith [a.1,a.2.1,b.1,b.2.1]

theorem rationalSupport {s : Set ℕ} {Q P : ℝ[X]} (h : Represents s Q P 0)
    (hq : Q.eval (1/2) ≠ 0) : IsSemilinearSet s := by
  let d := max P.natDegree Q.natDegree + 1
  obtain ⟨n,m,ne,hw⟩ := Finite.exists_ne_map_eq_of_infinite (window d s)
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ window d s i = window d s j := by
    rcases ne.lt_or_gt with a|a
    · exact ⟨n,m,a,hw⟩
    · exact ⟨m,n,a,hw.symm⟩
  obtain ⟨A,ha,da⟩ := allShifts h i
  obtain ⟨B,hb,db⟩ := allShifts h j
  have he (r : ℕ) (hr : r < d) : ind s (i+r) = ind s (j+r) := by
    have eq : i+r ∈ s ↔ j+r ∈ s := by simpa [window] using congrFun e ⟨r,hr⟩
    simp [ind,eq]
  have ab : A = B := (samePrefix d i j A B ha hb he).resolve_right (by
    have := natDegree_sub_le A B
    unfold d
    omega)
  have ev (r : ℕ) : tail s (i+r) (1/2) = tail s (j+r) (1/2) := by
    induction r with
    | zero =>
      have hx : (1:ℝ)/2 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
      apply mul_left_cancel₀ hq
      rw [Nat.add_zero, Nat.add_zero, ← ha _ hx, ← hb _ hx, ab]
    | succ r ih =>
      have eq := fairUnique _ _ _ ih
      have hx : (1:ℝ)/2 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
      rw [(bounded s (i+r) hx).2.2, (bounded s (j+r) hx).2.2,
        show ind s (i+r) = ind s (j+r) by simp [ind,eq]] at ih
      exact mul_left_cancel₀ (rangeZ hx).1.ne' (add_left_cancel ih)
  rw [Nat.isSemilinearSet_iff_ultimately_periodic]
  refine ⟨i,j-i,by omega,?_⟩
  intro n hn
  have hn' := fairUnique _ _ _ (ev (n-i))
  rwa [show i+(n-i) = n by omega, show j+(n-i) = n+(j-i) by omega] at hn'

end CountTail
