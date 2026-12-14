import Height
import Mathlib.NumberTheory.Bertrand

namespace FactorialCircuit
open Nat Finset

-- Separate prime powers in the central binomial coefficient at sqrt(2m).
-- The contribution above that point has no repeated primes.
theorem central_upper (m : ℕ) (hm : 0 < m) :
    m.centralBinom ≤ (2*m)^((2*m).sqrt) * primorial (2*m) := by
  let S := primesLE (2*m)
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have prod : m.centralBinom = ∏ p ∈ S, f p := by
    apply Eq.trans (prod_pow_factorization_centralBinom m).symm
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    by_contra hp
    apply h
    unfold f; rw [factorization_eq_zero_of_not_prime _ hp, pow_zero]
  rw [prod, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ (2*m).sqrt)]
  apply mul_le_mul'
  · have ct : (S.filter (· ≤ (2*m).sqrt)).card ≤ (2*m).sqrt := by
      have sub : S.filter (· ≤ (2*m).sqrt) ⊆ Icc 1 (2*m).sqrt := by
        intro p hp
        obtain ⟨hin,le⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_primesLE.mp hin).2.pos,le⟩
      simpa using card_le_card sub
    have hpos : 0 < 2*m := by omega
    refine (prod_le_prod' fun p _ => (show f p ≤ 2*m from
      pow_factorization_choose_le hpos)).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right hpos ct
  · have le : ∀ p ∈ S.filter (fun x => ¬ x ≤ (2*m).sqrt), f p ≤ p := by
      intro p hp
      obtain ⟨hin,gt⟩ := mem_filter.mp hp
      have sq : 2*m < p^2 := by rw [pow_two]; exact Nat.sqrt_lt.mp (by omega)
      exact (Nat.pow_le_pow_right (mem_primesLE.mp hin).2.pos
        (factorization_choose_le_one sq)).trans (le_of_eq (pow_one p))
    refine (prod_le_prod' le).trans ?_
    rw [primorial_eq_prod_primesLE]
    apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
    exact fun p hp _ => (mem_primesLE.mp hp).2.pos

theorem primorial_lower (m : ℕ) (hm : 512 ≤ m) :
    4^(2*m/3) < primorial (2*m) := by
  by_contra! h
  have hu := central_upper m (by omega)
  have lo := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have bound := Nat.mul_le_mul_left m (hu.trans (Nat.mul_le_mul_left _ h))
  rw [← Nat.mul_assoc] at bound
  exact (not_le_of_gt lo) (bound.trans (bertrand_main_inequality hm))

-- Coverage means at least one occurrence of each prime, with no upper bound
-- on any extraneous primes or on the number of repeated factors.
def Covers (b k u : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → b < p → p ≤ k → p ∣ u

theorem cover_size {m b u : ℕ} (hm : 512 ≤ m) (pos : 0 < u)
    (h : Covers b (2*m) u) : 4^(2*m/3) < 4^b * u := by
  have dv : primorial (2*m) ∣ primorial b * u := by
    rw [primorial_eq_prod_primesLE]
    apply prod_primes_dvd _ (fun p hp => (mem_primesLE.mp hp).2.prime)
    intro p hp
    obtain ⟨le,pp⟩ := mem_primesLE.mp hp
    by_cases hb : p ≤ b
    · exact dvd_mul_of_dvd_left (pp.dvd_primorial_iff.mpr hb) _
    · exact dvd_mul_of_dvd_right (h p pp (by omega) le) _
  exact (primorial_lower m hm).trans_le
    ((Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) pos) dv).trans
      (Nat.mul_le_mul_right u (primorial_le_four_pow b)))

-- Already the primes in the upper 15/16 of [1,2^s-6] force s layers.
theorem band_depth {s b d : ℕ} {x : ℤ}
    (hs : 11 ≤ s) (hb : 16*b ≤ 2^s-6)
    (hx : Available d x) (hn : x ≠ 0) (cov : Covers b (2^s-6) x.natAbs) :
    s ≤ d := by
  let m := 2^(s-1)-3
  have lower : 1024 ≤ 2^(s-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ s-1 by omega)
  have eq : 2^s = 2^(s-1)*2 := by rw [← pow_succ,show s-1+1=s by omega]
  have hm : 512 ≤ m := by unfold m; omega
  have eq' : 2^s-6 = 2*m := by unfold m;omega
  rw [eq'] at cov
  have le := cover_size hm (Int.natAbs_pos.mpr hn) cov
  have hu := le.trans_le (Nat.mul_le_mul_left (4^b) (bound hx))
  unfold cap at hu
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add] at hu
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
  by_contra! h
  have hd : 2^d ≤ 2^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega
#print axioms central_upper
#print axioms primorial_lower
#print axioms band_depth
end FactorialCircuit
