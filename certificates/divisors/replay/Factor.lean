module
public import Count
@[expose] public section
namespace Sun

def factors : List (ℕ × ℕ) → Bool
  | [] => true
  | (e,d)::xs =>
    decide (1 < d) && decide (d < 2^e-5) && (5 % d == 2^e % d) && factors xs

def marked : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (e,_)::xs => 2^e ||| marked xs

theorem factors_ok {xs : List (ℕ × ℕ)} (h : factors xs = true) : Safe (marked xs) := by
  induction xs with
  | nil =>
    intro e he
    simp [marked] at he
  | cons head xs ih =>
    obtain ⟨e,d⟩ := head
    simp only [factors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨lo,hi⟩,hm⟩,tail⟩ := h
    rw [marked]
    refine combine (single ?_) (ih tail)
    intro hp
    have dv : d ∣ 2^e - 5 := (Nat.modEq_iff_dvd' (by omega : 5 ≤ 2^e)).mp hm
    have := (Nat.dvd_prime hp).mp dv
    omega

theorem repack {a b : ℕ} (h : Safe a) (eq : a = b) : Safe b := eq ▸ h
#print axioms factors_ok
end Sun
