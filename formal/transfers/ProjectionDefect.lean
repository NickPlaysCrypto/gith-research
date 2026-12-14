import H1Methods.BitFilter

/-!
A bridge between McWeeny purification and lifting idempotents.
Divisibility here means a left factor. The input need not commute with
any preselected projector. There is no norm or spectral gap hypothesis.
-/

namespace ProjectionDefect

open H1Methods.BitFilter

variable {A : Type*} [Ring A]

def defect (x : A) : A := x * (1 - x)

/-- The output defect is a right multiple of the kth power of the input defect. -/
theorem gain (x : A) {k : ℕ} (hk : 0 < k) :
    (defect x) ^ k ∣ defect (gate x k k) := by
  have h : Commute x (1 - x) := (Commute.one_right x).sub_right (Commute.refl x)
  have hc := intertwine (h.pow_right k).eq k k
  obtain ⟨u, hu⟩ := at_zero x k k
  obtain ⟨v, hv⟩ := at_one x k k (by omega)
  refine ⟨u * v, ?_⟩
  unfold defect
  rw [hv, ← mul_assoc, hc, hu, h.eq, h.symm.mul_pow]
  simp only [mul_assoc]

/-- The corrected element represents the same residue modulo its original defect. -/
theorem correction (x : A) {k : ℕ} (hk : 0 < k) :
    defect x ∣ gate x k k - x := by
  have h : Commute x (1 - x) := (Commute.one_right x).sub_right (Commute.refl x)
  have hc := intertwine h.eq k k
  have d := dvd_pow_self x hk.ne'
  obtain ⟨u, hu⟩ := d.trans (at_zero x k k)
  obtain ⟨v, hv⟩ := (dvd_pow_self (1 - x) hk.ne').trans (at_one x k k (by omega))
  have eq : gate x k k - x = gate x k k * (1 - x) - x * (1 - gate x k k) := by
    rw [hc, sub_mul, one_mul, mul_sub, mul_one]
    abel
  refine ⟨u - v, ?_⟩
  rw [eq, hc, hv, hu, ← mul_assoc, ← h.eq, ← mul_assoc, ← mul_sub]
  rfl

/-- One step yields an exact idempotent when the input defect dies at order k. -/
theorem lift (x : A) {k : ℕ} (hk : 0 < k) (hn : (defect x) ^ k = 0) :
    gate x k k * gate x k k = gate x k k ∧ defect x ∣ gate x k k - x := by
  have h := gain x hk
  rw [hn, zero_dvd_iff, defect, mul_sub, mul_one, sub_eq_zero] at h
  exact ⟨h.symm, correction x hk⟩

end ProjectionDefect
