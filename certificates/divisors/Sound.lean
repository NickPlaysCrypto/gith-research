import Formula
import Mathlib.Data.Int.ModEq

namespace FactorialCircuit

theorem extend {i j x} (a : Available i x) (h : i ≤ j) : Available j x := by
  induction h with
  | refl => exact a
  | step _ ih => exact .keep ih

theorem E.available (e : E) : Available e.depth e.value := by
  induction e with
  | one => exact .one
  | two => exact .two
  | add a b ha hb =>
    exact Available.add (extend ha (le_max_left _ b.depth)) (extend hb (le_max_right _ _))
  | sub a b ha hb =>
    exact Available.sub (extend ha (le_max_left _ b.depth)) (extend hb (le_max_right _ _))
  | mul a b ha hb =>
    exact Available.mul (extend ha (le_max_left _ b.depth)) (extend hb (le_max_right _ _))

theorem E.correct {m : ℕ} (hm : 2 < m) (e : E) :
    run m e < m ∧ (run m e : ℤ) ≡ e.value [ZMOD (m : ℤ)] := by
  have h : 0 < m := by omega
  induction e with
  | one => exact ⟨show 1 < m by omega, by change ((1 : ℕ) : ℤ) ≡ 1 [ZMOD (m : ℤ)]; simp⟩
  | two => exact ⟨hm, by change ((2 : ℕ) : ℤ) ≡ 2 [ZMOD (m : ℤ)]; simp⟩
  | add a b ha hb =>
    change (run m a + run m b) % m < m ∧
      (((run m a + run m b) % m : ℕ) : ℤ) ≡ value a + value b [ZMOD (m : ℤ)]
    refine ⟨Nat.mod_lt _ h, ?_⟩
    rw [Int.natCast_mod,Int.natCast_add]
    exact (Int.mod_modEq _ _).trans (ha.2.add hb.2)
  | sub a b ha hb =>
    change (run m a + m - run m b) % m < m ∧
      (((run m a + m - run m b) % m : ℕ) : ℤ) ≡ value a - value b [ZMOD (m : ℤ)]
    refine ⟨Nat.mod_lt _ h, ?_⟩
    rw [Int.natCast_mod,Int.natCast_sub (hb.1.le.trans (Nat.le_add_left _ _)),Int.natCast_add]
    have h0 : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have ha' := ha.2.add h0
    rw [add_zero] at ha'
    exact (Int.mod_modEq _ _).trans (ha'.sub hb.2)
  | mul a b ha hb =>
    change (run m a * run m b) % m < m ∧
      (((run m a * run m b) % m : ℕ) : ℤ) ≡ value a * value b [ZMOD (m : ℤ)]
    refine ⟨Nat.mod_lt _ h, ?_⟩
    rw [Int.natCast_mod,Int.natCast_mul]
    exact (Int.mod_modEq _ _).trans (ha.2.mul hb.2)

theorem E.divides_iff {m : ℕ} (hm : 2 < m) (e : E) :
    m ∣ e.value.natAbs ↔ run m e = 0 := by
  obtain ⟨lt,h⟩ := e.correct hm
  have eq : (run m e : ℤ) = e.value % (m : ℤ) :=
    (Int.emod_eq_of_lt (by omega) (by omega)).symm.trans h
  rw [← Int.natAbs_natCast m,Int.natAbs_dvd_natAbs,Int.dvd_iff_emod_eq_zero,← eq]
  simp
#print axioms E.available
#print axioms E.correct
#print axioms E.divides_iff
end FactorialCircuit
