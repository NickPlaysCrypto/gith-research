import ParityStrips.Frequency

/-!
A binary path realization by a linear functional and a three-term recurrence.
Only the subspace of polynomials of degree at most w−2 is constrained.
-/
open Polynomial Finset
noncomputable section
namespace ParityStrips

abbrev Form := K →ₗ[Bit] Bit

def correction (t : K) : K →ₗ[Bit] K where
  toFun x := (t^2+t)*x^2 + x
  map_add' x z := by rw [CharTwo.add_sq]; ring
  map_smul' b x := by rcases bits b with rfl|rfl <;> simp

variable {w : ℕ} {y : K}

theorem no_inverse (hw : 0 < w) (hy : IsPrimitiveRoot y (2^w+1))
    (q : Bit[X]) (hq : q ∈ degreeLT Bit (w-1)) (b : Bit) :
    (freq y + bit b) * aeval (freq y) q + 1 ≠ 0 := by
  intro eq
  by_cases hz : q = 0
  · simp [hz] at eq
  have hd := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hq)
  have h : (X + C b) * q + 1 = 0 := by
    apply short_poly hy
    · apply natDegree_add_le _ _ |>.trans_lt
      apply max_lt
      · apply natDegree_mul_le.trans_lt
        rw [natDegree_X_add_C]
        omega
      · simpa
    · simpa [bit] using eq
  have e := congrArg (eval b) h
  simp [CharTwo.add_self_eq_zero] at e

theorem form_exists (hw : 0 < w) (hy : IsPrimitiveRoot y (2^w+1)) :
    ∃ L : Form, L 1 = 1 ∧ ∀ q ∈ degreeLT Bit (w-1),
      L ((freq y ^ 2 + freq y) * (aeval (freq y) q)^2) = L (aeval (freq y) q) := by
  let t := freq y
  let A := (correction t).comp (aeval t (R := Bit)).toLinearMap
  let S := (degreeLT Bit (w-1)).map A
  have hn : (1 : K) ∉ S := by
    rintro ⟨q,hq,he⟩
    let x := aeval t q
    change (t^2+t)*x^2+x = 1 at he
    have eq : (t*x+1)*((t+1)*x+1) = 0 := by
      calc
        _ = (t^2+t)*x^2+x+1 + 2*(t*x) := by ring
        _ = 0 := by simp only [he, CharTwo.two_eq_zero (R := K), zero_mul, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp eq with h|h
    · apply no_inverse hw hy q hq 0; simpa [t,x] using h
    · apply no_inverse hw hy q hq 1; simpa [t,x] using h
  obtain ⟨L,hl,hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨L,(bits _).resolve_left hl,fun q hq => ?_⟩
  have e : L (A q) ∈ S.map L := ⟨_,⟨q,hq,rfl⟩,rfl⟩
  rw [hS, Submodule.mem_bot] at e
  change L ((t^2+t)*(aeval t q)^2 + aeval t q) = 0 at e
  rw [map_add, CharTwo.add_eq_zero] at e
  exact e

def diag (L : Form) (t x : K) := L (t*x^2)

def path (L : Form) (t : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n+2 => (t + bit (diag L t (path L t (n+1)))) * path L t (n+1) + path L t n

variable (L : Form) (t : K)

theorem path_poly (n : ℕ) : ∃ q : Bit[X], q.natDegree ≤ n ∧
    aeval t q = path L t (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1,by simp,by simp [path]⟩
    | succ k =>
      obtain ⟨q,hq,eq⟩ := ih k (by omega)
      have prev : ∃ p : Bit[X], p.natDegree ≤ k ∧ aeval t p = path L t k := by
        cases k with
        | zero => exact ⟨0,by simp,by simp [path]⟩
        | succ j =>
          obtain ⟨p,hp,ep⟩ := ih j (by omega)
          exact ⟨p,by omega,ep⟩
      obtain ⟨p,hp,ep⟩ := prev
      refine ⟨(X + C (diag L t (path L t (k+1)))) * q + p, ?_, ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
        apply natDegree_mul_le.trans
        rw [natDegree_X_add_C]
        omega
      · rw [map_add, map_mul, map_add, aeval_X, aeval_C, eq, ep]
        exact (path.eq_3 L t k).symm

theorem scalar (b : Bit) (x : K) : L (bit b * x) = b * L x := by
  rcases bits b with rfl|rfl <;> simp

theorem path_pair (n : ℕ) (x : K) :
    L (path L t (n+2) * x) =
    L (t * path L t (n+1) * x) +
      diag L t (path L t (n+1)) * L (path L t (n+1) * x) + L (path L t n * x) := by
  rw [path.eq_3, add_mul, add_mul, add_mul, map_add, map_add, mul_assoc (bit _), scalar]

theorem path_norm (n : ℕ) (h : L ((t^2+t)*(path L t (n+1))^2) = L (path L t (n+1)))
    (hn : L ((path L t (n+1))^2) = 1) :
    L ((path L t (n+2))^2) = L (path L t (n+1)) + L ((path L t n)^2) := by
  rw [path.eq_3, CharTwo.add_sq, mul_pow, CharTwo.add_sq, add_mul, map_add, map_add]
  rw [← h, add_mul, map_add]
  congr 2
  have hb (b : Bit) : bit b ^ 2 = bit b := by rcases bits b with rfl|rfl <;> simp
  rw [hb, scalar, hn, mul_one]
  rfl

structure Good (L : Form) (t : K) (w : ℕ) : Prop where
  unit : L 1 = 1
  adjust : ∀ q ∈ degreeLT Bit (w-1), L ((t^2+t)*(aeval t q)^2) = L (aeval t q)

theorem orthogonal (g : Good L t w) (n : ℕ) (hn : n ≤ w) (j : ℕ)
    (hj : j ≤ n) (hjw : j < w) :
    L (path L t (n+1)*path L t (j+1)) = if n = j then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero =>
      have : j = 0 := by omega
      simp [this, path, g.unit]
    | succ k =>
      have row (i : ℕ) (hi : i ≤ k) := ih k (by omega) (by omega) i hi (by omega)
      have prev (i : ℕ) (hi : i ≤ k) :
          L (path L t k * path L t (i+1)) = if k = i+1 then 1 else 0 := by
        cases k with
        | zero => simp [path]
        | succ m =>
          by_cases e : i = m+1
          · subst i
            rw [mul_comm, ih (m+1) (by omega) (by omega) m (by omega) (by omega)]
            simp
          · rw [ih m (by omega) (by omega) i (by omega) (by omega)]
            simp
      by_cases e : j = k+1
      · subst j
        rw [if_pos rfl, ← sq]
        obtain ⟨q,hq,eq⟩ := path_poly L t k
        have hc : q ∈ degreeLT Bit (w-1) :=
          mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show q.natDegree < w-1 by omega)))
        have had := g.adjust q hc
        rw [eq] at had
        have norm := row k le_rfl
        rw [if_pos rfl, ← sq] at norm
        rw [path_norm L t k had norm]
        have v := row 0 (by omega)
        rw [path.eq_2, mul_one] at v
        cases k with
        | zero => simp [path,g.unit]
        | succ m =>
          have u := ih m (by omega) (by omega) m le_rfl (by omega)
          rw [← sq, if_pos rfl] at u
          rw [v, u]; simp
      rw [if_neg (Ne.symm e), path_pair, row j (by omega), prev j (by omega)]
      by_cases ej : k = j
      · subst j
        rw [mul_assoc, ← sq, if_pos rfl, mul_one, if_neg (by omega : k ≠ k+1),
          add_zero, diag, CharTwo.add_self_eq_zero]
      have eq := path_pair L t j (path L t (k+1))
      rw [mul_comm (path L t (j+2)), row (j+1) (by omega),
        mul_comm (path L t (j+1)), row j (by omega),
        mul_right_comm t, mul_comm (path L t j)] at eq
      have ez : L (path L t (k+1) * path L t j) = 0 := by
        cases j with
        | zero => simp [path]
        | succ m => rw [row m (by omega), if_neg (by omega)]
      rw [ez, if_neg ej, mul_zero, add_zero, add_zero] at eq
      rw [if_neg ej, mul_zero, add_zero, ← eq, CharTwo.add_self_eq_zero]

end ParityStrips
