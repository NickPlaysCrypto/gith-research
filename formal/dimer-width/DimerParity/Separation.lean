import DimerParity.Splitting

/-!
The ratio F e x / x separates new signed powers modulo the previous field.
Its period cannot drop because the earlier field contains no nontrivial cube root of unity.
-/
open Finset Function
open scoped Pointwise Classical
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2] {e d i : ℕ} {x : K}

theorem fixed_mul (h : F e x = x) (m : ℕ) : F (e*m) x = x :=
  (Fperiod _ _).mpr (((Fperiod _ _).mp h).mul_const m)

theorem ratio_new (hn : x ≠ 0) (hd : F (3^i*3) x = x) (he : F (3^i) x ≠ x) :
    F (3^i) (F (3^i) x / x) ≠ F (3^i) x / x := by
  let q := 3^i
  let r := F q x / x
  change F q r ≠ r
  intro h
  have hs : F q x = r*x := (div_mul_cancel₀ _ hn).symm
  have hr : r^3 = 1 := by
    change F (q*3) x = x at hd
    rw [show q*3 = q+(q+q) by omega, Fadd, Fadd, hs, map_mul, h, hs, map_mul, h, map_mul, h, hs] at hd
    apply mul_right_cancel₀ hn
    linear_combination hd
  have h3 : r^(3^(i+1)) = 1 := by rw [pow_succ, mul_comm, pow_mul, hr, one_pow]
  have hi : r = r⁻¹ := h.symm.trans (inverse_frob h3)
  have hr0 : r ≠ 0 := div_ne_zero ((map_ne_zero _).mpr hn) hn
  have heq : r^2=1 := calc
    _ = r*r⁻¹ := by rw [sq, ← hi]
    _ = 1 := mul_inv_cancel₀ hr0
  rw [show (3:ℕ) = 2+1 by decide, pow_succ, heq, one_mul] at hr
  exact he ((div_eq_one_iff_eq hn).mp hr)

theorem inverse_avoid {a b : ℕ} (hd : F d x = x) (ho : Odd d) (hn : x ≠ 0)
    (hx : x ≠ 1) : F a x ≠ (F b x)⁻¹ := by
  intro h
  have hs : ∀ n, F (a * (2*n)) x = F (b * (2*n)) x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hx2 : F (a+a) x = F (b+b) x := by
        rw [Fadd, h, map_inv₀, ← Fadd, add_comm a b, Fadd, h, map_inv₀, inv_inv, Fadd]
      rw [show 2*(n+1) = 2+2*n by omega, mul_add, mul_add b, mul_two, mul_two,
        add_comm (a+a), add_comm (b+b), Fadd (a*(2*n)), Fadd (b*(2*n)), hx2, ← Fadd, add_comm, Fadd (b+b), ih, ← Fadd, add_comm, Fadd (b*(2*n))]
  obtain ⟨n,he⟩ := ho
  have h2 : F (a*d) x = (F (b*d) x)⁻¹ := by
    rw [he, mul_add, mul_add b, mul_one, mul_one, Fadd, Fadd, h, map_inv₀, ← Fadd, add_comm _ b, Fadd, hs, ← Fadd, add_comm, Fadd]
  rw [mul_comm a d, mul_comm b d, fixed_mul hd a, fixed_mul hd b] at h2
  apply hx
  apply frobenius_inj K 2
  rw [frobenius_def, map_one, sq]
  calc
    _ = x*x⁻¹ := by rw [← h2]
    _ = 1 := mul_inv_cancel₀ hn

abbrev Index (d : ℕ) := Option (Bool × Fin d)

def pick (x : K) : Index d → K
  | none => 1
  | some (false,j) => F j.val x
  | some (true,j) => (F j.val x)⁻¹

theorem pick_ne (hn : x ≠ 0) (j : Index d) : pick x j ≠ 0 := by
  rcases j with _|⟨b,j⟩
  · exact one_ne_zero
  cases b <;> simp [pick, hn]

theorem pick_fixed (hd : F d x = x) (j : Index d) : F d (pick x j) = pick x j := by
  have eq (a : ℕ) : F d (F a x) = F a x := by rw [← Fadd, add_comm, Fadd, hd]
  rcases j with _|⟨b,j⟩
  · exact map_one _
  cases b <;> simp [pick, map_inv₀, eq]

theorem pick_inj (hn : x ≠ 0) (hd : F (3^i*3) x = x) (hs : F (3^i) x ≠ x) :
    Injective (pick (d := 3^i*3) x) := by
  have hx : x ≠ 1 := fun h => hs (by rw [h,map_one])
  have ho : Odd (3^i*3) := (by decide : Odd 3).pow.mul (by decide)
  have h1 (j : ℕ) : F j x ≠ 1 := fun h => hx ((F j).injective (by rw [h,map_one]))
  have h2 (j k : Fin (3^i*3)) (h : F j.val x = F k.val x) : j = k :=
    Fin.ext (distinct hd hs (mem_range.mpr j.isLt) (mem_range.mpr k.isLt) h)
  rintro (_|⟨b,j⟩) (_|⟨c,k⟩) h
  · rfl
  · cases c <;> simp [pick] at h <;> first | exact (h1 _ h.symm).elim | exact (h1 _ h).elim
  · cases b <;> simp [pick, h1] at h
  cases b <;> cases c <;> simp only [pick, inv_inj] at h
  · rw [h2 _ _ h]
  · exact (inverse_avoid hd ho hn hx h).elim
  · exact (inverse_avoid hd ho hn hx h.symm).elim
  · rw [h2 _ _ h]

theorem pick_ratio (j : Index d) (e : ℕ) :
    F e (pick x j) / pick x j = pick (F e x / x) j := by
  have eq (a : ℕ) : F e (F a x) = F a (F e x) := by rw [← Fadd, add_comm, Fadd]
  rcases j with _|⟨b,j⟩
  · simp [pick]
  cases b <;> simp [pick, map_inv₀, eq, div_eq_mul_inv, mul_comm]

end DimerStrip.Parity
