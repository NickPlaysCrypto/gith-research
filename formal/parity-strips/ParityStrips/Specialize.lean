import ParityStrips.Hankel

/-! A determinant with odd constant term cannot vanish at a ratio
with even numerator and odd denominator. No division in characteristic two. -/
open Polynomial
noncomputable section
namespace ParityStrips

def atReal (x : ℝ) := eval₂RingHom (Int.castRingHom ℝ) x
def atBit := eval₂RingHom (Int.castRingHom Bit) 0

theorem denominator {x : ℝ} {p q : ℕ} (hp : Even p) (hq : Odd q)
    (hx : x * q = p) (f : ℤ[X]) :
    ∃ (k : ℕ) (z : ℤ), (q : ℝ)^k * atReal x f = z ∧ (z : Bit) = atBit f := by
  have ep : (p : Bit) = 0 := by
    obtain ⟨a,ha⟩ := hp
    rw [ha, Nat.cast_add,CharTwo.add_self_eq_zero]
  have eq : (q : Bit) = 1 := by
    obtain ⟨a,ha⟩ := hq
    simp [ha,CharTwo.two_eq_zero]
  induction f using Polynomial.induction_on with
  | C a =>
    exact ⟨0,a,by simp [atReal],by simp [atBit]⟩
  | add f g ih ig =>
    obtain ⟨i,a,ha,ea⟩ := ih
    obtain ⟨j,b,hb,eb⟩ := ig
    refine ⟨i+j,(q : ℤ)^j*a+(q : ℤ)^i*b,?_,?_⟩
    · rw [map_add,pow_add,mul_add,mul_right_comm,mul_comm ((q : ℝ)^i * atReal x f),
        ha,mul_assoc ((q : ℝ)^i),hb]
      simp
    · simp [eq,ea,eb]
  | monomial n a ih =>
    obtain ⟨i,z,he,ez⟩ := ih
    refine ⟨i+1,z*p,?_,?_⟩
    · rw [pow_succ,pow_succ,← mul_assoc (C a),map_mul]
      have hv : atReal x X = x := by simp [atReal]
      rw [hv, mul_mul_mul_comm, he, mul_comm (q : ℝ) x, hx]
      simp
    · simp [ep,atBit]

theorem specialize {x : ℝ} {p q : ℕ} (hp : Even p) (hq : Odd q) (hx : x * q = p)
    (f : ℤ[X]) (h : atBit f ≠ 0) : atReal x f ≠ 0 := by
  obtain ⟨k,z,he,hz⟩ := denominator hp hq hx f
  intro e
  rw [e, mul_zero] at he
  have h0 : z = 0 := by exact_mod_cast he.symm
  apply h
  rw [← hz,h0,Int.cast_zero]

end ParityStrips
