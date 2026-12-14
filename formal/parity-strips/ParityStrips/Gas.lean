import ParityStrips.Occupancy

/-!
A soft interaction between adjacent occupied edges. At a base vertex with
k ordinary occupied edges there are choose(k,2) pairs. On a zero row there
is also a pendant edge. Its two possible states contribute 1 and η^k.
-/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips

variable {w : ℕ} {R S : Type} [CommRing R] [CommRing S]

def site (b : Bit) (η : R) (k : ℕ) : R :=
  η^(k.choose 2) * (if b = 0 then 1 + η^k else 1)

def gasColumn (b : Fin w → Bit) (η : R) : Op (Fin w) R where
  toFun v A := ∑ E : Inside w, ∑ B : Mask w,
    (∏ i, site (b i) η (countAt A B E i))*v B
  map_add' v z := by funext A; simp [mul_add,sum_add_distrib]
  map_smul' c v := by
    funext A
    simp [mul_sum, mul_left_comm]

def gas (b : Fin w → Bit) (η : R) (n : ℕ) : R := (gasColumn b η ^ n) empty ∅

theorem site_zero (b : Bit) (k : ℕ) : site b (0 : Bit) k =
    if k ≤ 1 then if k = 0 then b else 1 else 0 := by
  rcases k with _|_|k
  · rcases bits b with rfl | rfl <;> simp [site,CharTwo.add_self_eq_zero]
  · simp [site]
  · have h := Nat.choose_pos (show 2 ≤ k+2 by omega)
    rw [site, zero_pow h.ne', zero_mul, if_neg (by omega)]

theorem gas_zero (b : Fin w → Bit) : gasColumn b (0 : Bit) = column b := by
  apply LinearMap.ext
  intro v
  funext A
  change (∑ E : Inside w, ∑ B : Mask w,
    (∏ i, site (b i) (0 : Bit) (countAt A B E i))*v B) = _
  rw [column_formula]
  refine sum_congr rfl fun E _ => sum_congr rfl fun B _ => ?_
  congr 1
  by_cases h : ∀ i, countAt A B E i ≤ 1
  · simp [site_zero,h,gaps,prod_filter]
  rw [if_neg h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply prod_eq_zero (mem_univ i)
  rw [site_zero, if_neg (not_le.mpr hi)]

theorem map_site (f : R →+* S) (b : Bit) (η : R) (k : ℕ) :
    f (site b η k) = site b (f η) k := by
  unfold site
  split <;> simp

theorem map_gas_state (f : R →+* S) (b : Fin w → Bit) (η : R) (n : ℕ) :
    f ∘ ((gasColumn b η ^ n) empty) = (gasColumn b (f η) ^ n) empty := by
  induction n with
  | zero => funext A; simp [empty]
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
    funext A
    simp [gasColumn,map_sum,map_prod,map_site]

theorem map_gas (f : R →+* S) (b : Fin w → Bit) (η : R) (n : ℕ) :
    f (gas b η n) = gas b (f η) n := congrFun (map_gas_state f b η n) ∅

end ParityStrips
