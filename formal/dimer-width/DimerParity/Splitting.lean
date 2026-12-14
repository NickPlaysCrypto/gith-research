import DimerParity.Frobenius

/-!
The reciprocal of a new frequency has relative trace zero in a cubic step.
This puts both longitudinal roots inside the same Frobenius period as the
frequency. No primitive-element assumption on the longitudinal root is made.
-/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2] {e : ℕ}

theorem cube_freq {z : K} (hz : z ≠ 0) :
    freq z ^ 3 + freq z ^ 2 = z^3 + (z^3)⁻¹ := by
  have h : freq z ^ 2 = 1 + (z^2 + (z⁻¹)^2) := by simp [freq, CharTwo.add_sq]
  rw [pow_succ, ← mul_add_one, h,
    show freq z + 1 = z + z⁻¹ by rw [freq, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]]
  have eq : (1 + (z^2+(z⁻¹)^2))*(z+z⁻¹) = z^3+(z^3)⁻¹ + 2*(z+z⁻¹) := by
    field_simp; ring
  rw [eq, CharTwo.two_eq_zero, zero_mul, add_zero]

omit [CharP K 2] in
theorem diff_cube {x y c : K} (hn : x ≠ y)
    (hx : x^3 = c*(x+1)) (hy : y^3 = c*(y+1)) : x^2+x*y+y^2=c := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hx - hy

omit [CharP K 2] in
theorem roots_trace {x y z c : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x^3 = c*(x+1)) (hy : y^3 = c*(y+1)) (hz : z^3 = c*(z+1)) :
    x+y+z=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linear_combination diff_cube hxy hx hy - diff_cube hxz hx hz

theorem trace_inv {t : K} (hn : F e t ≠ t)
    (h : F e (t^3+t^2) = t^3+t^2) (hd : F (e*3) t = t) :
    t⁻¹ + F e t⁻¹ + F e (F e t⁻¹) = 0 := by
  have ht : t ≠ 0 := by intro eq; apply hn; rw [eq,map_zero]
  have ha : t⁻¹ ≠ F e t⁻¹ := by rw [map_inv₀, Ne, inv_inj]; exact Ne.symm hn
  have hb : F e t⁻¹ ≠ F e (F e t⁻¹) := fun eq => ha ((F e).injective eq)
  have hc : t⁻¹ ≠ F e (F e t⁻¹) := by
    intro eq
    apply ha
    have hh := congrArg (F e) eq
    rw [← Fadd, ← Fadd, show e+e+e = e*3 by omega, map_inv₀ (F (e*3)), hd] at hh
    exact hh.symm
  let c := (t^3+t^2)⁻¹
  have hf : F e c = c := by rw [show c = _ from rfl, map_inv₀, h]
  have hx : t⁻¹^3 = c*(t⁻¹+1) := by
    have h1 : t ≠ 1 := fun eq => hn (by rw [eq,map_one])
    have hp : t+1 ≠ 0 := fun hz => h1 (CharTwo.add_eq_zero.mp hz)
    unfold c
    rw [show t^3+t^2=t^2*(t+1) by ring]
    field_simp; ring
  have pass (x : K) (he : x^3=c*(x+1)) : (F e x)^3=c*(F e x+1) := by
    simpa only [map_pow, map_mul, map_add, hf, map_one] using congrArg (F e) he
  exact roots_trace ha hc hb hx (pass _ hx) (pass _ (pass _ hx))

theorem split_aux {t y : K} (hy : y^2+y=t⁻¹)
    (ht : t⁻¹ + F e t⁻¹ + F e (F e t⁻¹) = 0) : F (e*3) y = y := by
  let a := y + F e y + F e (F e y)
  have hs : a^2 = a := by
    rw [← CharTwo.add_eq_zero]
    rw [← hy] at ht
    simp only [map_pow, map_add] at ht
    unfold a
    rw [CharTwo.add_sq, CharTwo.add_sq]
    convert ht using 1
    abel
  have hfa : F e a = a := by
    have h0 : a * (a-1) = 0 := by rw [mul_sub, ← sq, hs, mul_one, sub_self]
    rcases mul_eq_zero.mp h0 with h0|h0
    · rw [h0,map_zero]
    rw [sub_eq_zero.mp h0,map_one]
  unfold a at hfa
  rw [map_add, map_add, ← Fadd, ← Fadd] at hfa
  rw [show e*3 = e+(e+e) by omega]
  linear_combination hfa

open Polynomial in
theorem split_choice [IsAlgClosed K] {t : K} (hn : F e t ≠ t)
    (h : F e (t^3+t^2) = t^3+t^2) (hd : F (e*3) t = t) :
    ∃ b ∈ choices t, F (e*3) b = b := by
  let p := C (1 : K)*Polynomial.X^2 + C 1*Polynomial.X + C t⁻¹
  have hp : p.degree ≠ 0 := by
    unfold p; rw [degree_quadratic one_ne_zero]; decide
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p hp
  have eq : y^2+y=t⁻¹ := by simpa [p, IsRoot, CharTwo.add_eq_zero] using hy
  have ht : t ≠ 0 := fun ez => hn (by rw [ez,map_zero])
  have hne : y*(y+1) ≠ 0 := by rw [mul_add, mul_one, ← sq, eq]; exact inv_ne_zero ht
  obtain ⟨h0,h1⟩ := mul_ne_zero_iff.mp hne
  refine ⟨(y+1)/y, ⟨div_ne_zero h1 h0, ?_⟩, ?_⟩
  · have q : t * (y^2+y) = 1 := by rw [eq, mul_inv_cancel₀ ht]
    field_simp
    linear_combination -q + (y^2+y) * (CharTwo.two_eq_zero (R := K))
  · rw [map_div₀,map_add,map_one,split_aux eq (trace_inv hn h hd)]

theorem get_root [IsAlgClosed K] (i : ℕ) : ∃ z : K, IsPrimitiveRoot z (3^(i+1)) := by
  have : NeZero (↑(3^(i+1) : ℕ) : K) := by
    have he : (3 : K) = 1 := by
      rw [show (3 : K) = 2+1 by norm_num, CharTwo.two_eq_zero, zero_add]
    exact ⟨by simp [he]⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem zero_mode [IsAlgClosed K] {w : ℕ} [NeZero w] (hw : 3 ∣ w+1) :
    mode w (0 : K) := by
  obtain ⟨z,hz⟩ := get_root (K := K) 0
  have hi : IsPrimitiveRoot z 3 := hz
  have ha := hi.ne_one (by decide)
  have hn := hi.ne_zero (by decide)
  have hf : freq z = 0 := by
    have eq : z^2+z+1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
      linear_combination hi.pow_eq_one
    apply mul_left_cancel₀ hn
    rw [freq, mul_add, mul_add, mul_inv_cancel₀ hn, mul_one, mul_zero]
    linear_combination eq
  rw [← hf]
  exact mode_freq hn ha ((hi.pow_eq_one_iff_dvd _).mpr hw)

theorem orbit_data [IsAlgClosed K] {w : ℕ} [NeZero w] {i : ℕ} (hw : 3^(i+2) ∣ w+1) :
    ∃ t b : K, F (3^i) t ≠ t ∧ F (3^i*3) t = t ∧ b ∈ choices t ∧ F (3^i*3) b = b ∧
      ∀ j, mode w (F j t) := by
  obtain ⟨z,hz⟩ := get_root (K := K) (i+1)
  have hn := hz.ne_zero (by positivity)
  have h3 : (z^3)^(3^(i+1))=1 := by rw [← pow_mul, mul_comm, ← pow_succ]; exact hz.pow_eq_one
  have hd : F (3^i*3) (freq z) = freq z := by
    rw [← pow_succ, Ffreq, inverse_frob hz.pow_eq_one, freq, inv_inv, add_comm _ z]; rfl
  have hc : F (3^i) (freq z ^ 3 + freq z ^ 2) = freq z ^ 3 + freq z ^ 2 := by
    rw [cube_freq hn, map_add, map_inv₀, inverse_frob h3, inv_inv, add_comm]
  obtain ⟨b,hb,hf⟩ := split_choice (primitive_ne hz) hc hd
  refine ⟨_, b, primitive_ne hz, hd, hb, hf, ?_⟩
  intro j
  rw [Ffreq, F, iterateFrobenius_def]
  have hp : IsPrimitiveRoot (z^(2^j)) (3^(i+2)) :=
    hz.pow_of_coprime _ ((Nat.coprime_two_left.mpr ((by decide : Odd 3).pow)).pow_left _)
  exact mode_freq (hp.ne_zero (by positivity)) (hp.ne_one (by exact one_lt_pow₀ (by decide) (by omega)))
    ((hp.pow_eq_one_iff_dvd _).mpr hw)

end DimerStrip.Parity
