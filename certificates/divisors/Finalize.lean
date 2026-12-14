import Sound
namespace FactorialCircuit
noncomputable def sq (e : E) : E := .mul e e
noncomputable def thirdSquare (e : E) : E := sq (sq (sq e))
noncomputable def fourth (e : E) : E := sq (thirdSquare e)

theorem thirdSquare_value (e : E) : (thirdSquare e).value = e.value ^ 8 := by
  change ((e.value * e.value) * (e.value * e.value)) *
    ((e.value * e.value) * (e.value * e.value)) = e.value ^ 8
  rw [show 8 = 4+4 by rfl, pow_add,show 4 = 2+2 by rfl,pow_add,pow_two]

theorem fourth_value (e : E) : (fourth e).value = e.value ^ 16 := by
  change (thirdSquare e).value * (thirdSquare e).value = e.value ^ 16
  rw [thirdSquare_value,←pow_add]

theorem obstruction (a : E) {m k : ℕ} (hm : 2 < m) (dvd : m ∣ k.factorial)
    (r : E.run m a ≠ 0) : ¬ k.factorial ∣ a.value.natAbs := by
  intro h
  exact r ((a.divides_iff hm).mp (dvd.trans h))

theorem packageResult (e : E) {m k d : ℕ} (hm : 2 < m) (h : E.run m e = 0)
    (nz : E.run 83869 e = 66767) (hd : (fourth e).depth = d)
    (mul : k.factorial ∣ m^16) :
    Available d (fourth e).value ∧ 0 < (fourth e).value ∧
      k.factorial ∣ (fourth e).value.natAbs := by
  have hc : e.value ≠ 0 := by
    intro hz
    have dvd : 83869 ∣ e.value.natAbs := by rw [hz]; exact dvd_zero _
    have h' := (e.divides_iff (by decide : 2 < 83869)).mp dvd
    rw [nz] at h'
    exact (by decide : 66767 ≠ 0) h'
  have h0 := (e.divides_iff hm).mpr h
  refine ⟨hd ▸ (fourth e).available, ?_, ?_⟩
  · rw [fourth_value, show 16 = 8*2 by rfl, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ hc)
  · rw [fourth_value,Int.natAbs_pow]
    exact mul.trans (pow_dvd_pow_of_dvd h0 16)
#print axioms fourth_value
#print axioms packageResult
end FactorialCircuit
