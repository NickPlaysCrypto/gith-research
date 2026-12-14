import Std

/- Reusable rational inequalities and finite order lemmas inspired by
https://github.com/1337isnot1337/solved-conjectures/blob/f8920af96fef8f759d525e4bcfe13a2ad2e3cafa/research/erdos-endpoint-jumps/FOUR.md
Cinna Davis and GPT-6.2 Astra, collection attribution. Independent Lean proofs.
These are conditional results, with rational scalars. -/
namespace MethodLibrary.Jump

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Defect decomposition for a pivot splitting a fixed complementary mass. -/
theorem split (a x y : Rat) (mass : x+y=3-a) :
    1 - a*x*y = (4-a)*(1-a)^2/4 + a*(x-y)^2/4 := by
  have h : y = 3-a-x := by grind
  rw [h]
  grind

/-- Once the cycle sets the local square defects to zero, a product of
at least 2h leaves h^3/8 of gain. -/
theorem bonus (h m : Rat) (lo : 0 ≤ h) (hi : h ≤ 1) (prod : 2*h ≤ m) :
    h^3/8 ≤ (h/4)*((h-h/4)*m - (3+h)*h^2/4) := by
  have a := Rat.mul_le_mul_of_nonneg_left prod (square_nonneg h)
  have b := Rat.mul_le_mul_of_nonneg_left hi (Rat.pow_nonneg (n:=3) lo)
  grind

/-- Last heavy index. The choice of forward neighborhoods is arbitrary. -/
theorem lastHeavy (n : Nat) (b : Nat → Rat) (L : Rat) :
    (∀ i < n, b i < L) ∨
    ∃ i < n, L ≤ b i ∧ ∀ j < n, i < j → b j < L := by
  induction n with
  | zero => left; intro i hi; omega
  | succ n ih =>
    by_cases h : b n < L
    · rcases ih with h0 | ⟨i,hi,he,hf⟩
      · left; intro j hj
        by_cases eq : j = n
        · exact eq.symm ▸ h
        · exact h0 j (by omega)
      · right; refine ⟨i, by omega, he, ?_⟩
        intro j hj hij
        by_cases eq : j = n
        · exact eq.symm ▸ h
        · exact hf j (by omega) hij
    · right
      exact ⟨n, by omega, by grind, fun j hj hij => by omega⟩

/-- Eliminate an unknown local mass from two energy bounds without dividing.
Scale the two energies so that E ≥ z*t + c*(t-a)^2. -/
theorem energy (E z t c a : Rat) (hc : 0 ≤ c) (bound : z*t+c*(t-a)^2 ≤ E) :
    4*c*a*z - z^2 ≤ 4*c*E := by
  have h := Rat.mul_le_mul_of_nonneg_left bound hc
  have sq := square_nonneg (2*c*(t-a)+z)
  grind

/-- Weighted least squares after removing a common unknown shift.
A, B, D are the total weight, first moment and second moment. -/
theorem shift (A B D L k : Rat) (cs : B^2 ≤ A*D) :
    L*D ≤ (L+A)*(D-2*k*B+(A+L)*k^2) := by
  have := square_nonneg ((L+A)*k-B)
  grind

/-- Coefficientwise positivity on the nonnegative half-line. -/
theorem quartic_nonneg (a b c d e r : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 ≤ r) :
    0 ≤ a+b*r+c*r^2+d*r^3+e*r^4 := by
  have h1 := Rat.mul_nonneg hb hr
  have h2 := Rat.mul_nonneg hc (Rat.pow_nonneg (n:=2) hr)
  have h3 := Rat.mul_nonneg hd (Rat.pow_nonneg (n:=3) hr)
  have h4 := Rat.mul_nonneg he (Rat.pow_nonneg (n:=4) hr)
  grind

theorem firstCoefficient (p b : Rat) (hp : p ≤ 4/3) (hb : 0 ≤ b) :
    19/960 ≤ (2-(9*p/8+9*b/4))*(1-p/2)^2+(1-p/2)-
      (2+5*b)*(p-3*p^2/4-3*b/4) := by
  have h := square_nonneg (1-p)
  have pw : p*(1-p/2) ≤ 1/2 := by grind
  have pw2 := Rat.mul_le_mul_of_nonneg_right pw (show 0 ≤ 1-p/2 by grind)
  have qa : -11/8 ≤ -3/4-11*p/4+51*p^2/16 := by
    have sq := square_nonneg (51*p-22)
    grind
  have qb := Rat.mul_le_mul_of_nonneg_left qa hb
  have qc := square_nonneg (60*b-11)
  grind

theorem secondCoefficient (p b : Rat) (_hp : 0 ≤ p) (hu : p ≤ 4/3)
    (hb : 0 ≤ b) (bv : b ≤ 4/9) :
    0 ≤ (1-p/2)^2-(p-3*p^2/4-3*b/4)+(2-(9*p/8+9*b/4))*(1-p/2)+1/4 := by
  have h := square_nonneg (1-p)
  have hw : 0 ≤ 1-p/2 := by grind
  by_cases hC : 9*p/8+9*b/4 ≤ 2
  · have := Rat.mul_nonneg (show 0 ≤ 2-(9*p/8+9*b/4) by grind) hw
    grind
  · have lower : -1/2 ≤ 2-(9*p/8+9*b/4) := by grind
    have := Rat.mul_le_mul_of_nonneg_right lower hw
    have sq := square_nonneg (p-1+1/8)
    grind

/-- The cleared final quartic in FOUR.md, lines 239–273. All parameters
range over rationals, including the degenerate equality boundary. -/
theorem quartic (p b r : Rat) (hp : 0 ≤ p) (hu : p ≤ 4/3)
    (hb : 0 ≤ b) (bv : b ≤ 4/9) (hr : 0 ≤ r) :
    (p-3*p^2/4-3*b/4)*((1+r)^2+5*b*r) ≤
      ((1+r)^2-(9*p/8+9*b/4)*r)*(1-p/2+r/2)^2 := by
  have h0 : 0 ≤ (1-p/2)^2-(p-3*p^2/4-3*b/4) := by
    have := square_nonneg (1-p)
    grind
  have h1 := firstCoefficient p b hu hb
  have h2 := secondCoefficient p b hp hu hb bv
  have h3 : 0 ≤ (1-p/2)+(2-(9*p/8+9*b/4))/4 := by grind
  have h := quartic_nonneg _ _ _ _ (1/4) r h0
    (Rat.le_trans (by grind : (0:Rat) ≤ 19/960) h1) h2 h3 (by grind) hr
  grind

/-- Eliminate the cut index. The caller supplies its loss bound in
cross-multiplied form, so the argument needs no division at zero. -/
theorem lightCut (n : Nat) (windows : List Rat) (mass base value c : Rat)
    (hc : 0 ≤ c) (count : windows.length = n) (_positive : 0 < n)
    (total : windows.sum ≤ mass)
    (cut : ∀ w ∈ windows, value ≤ base + c*w) :
    (n:Rat)*(value-base) ≤ c*mass := by
  have all (xs : List Rat) (h : ∀ w ∈ xs, value ≤ base + c*w) :
      (xs.length:Rat)*(value-base) ≤ c*xs.sum := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      have h0 := h y (by simp)
      have h1 := ih (fun w hw => h w (List.mem_cons_of_mem y hw))
      rw [List.sum_cons, List.length_cons]
      grind
  rw [← count]
  exact Rat.le_trans (all windows cut) (Rat.mul_le_mul_of_nonneg_left total hc)

/-- A cut meets at most twice the total mass over all starting positions.
After the link estimate 32/3 this gives the source upper bound. -/
theorem cycleCap (n : Nat) (windows : List Rat) (value : Rat)
    (count : windows.length = n) (positive : 0 < n)
    (total : windows.sum ≤ 8)
    (cut : ∀ w ∈ windows, value ≤ 1 + (32/3)*w) :
    3*(n:Rat)*(value-1) ≤ 256 := by
  have h := lightCut n windows 8 1 value (32/3) (by grind) count positive total cut
  grind

/-- Aggregated cyclic polynomial, where r is 1/n and h=r²/2.
All n pivots within one class have equal weights. -/
def cyclic (h r : Rat) : Rat :=
  let a := (1-h)*r
  let c := 1-2*a
  let x := r+h*(1/2-2*r)
  let y := r+h/2
  let u := h/4
  u*((1-h)*(r+c+x)*(1-r+y) - (1-h)*x*y) +
    (1-u)*(c+2*a)*(1-h-2*a+x+y) + u*(1-u)*x*y

theorem cycleIdentity (h r : Rat) :
    cyclic h r - 1 = (h/4)*((h-h/4)*((r+h*(1/2-2*r))*(r+h/2))-(3+h)*h^2/4) := by
  unfold cyclic
  grind

theorem cycleGain (r : Rat) (lo : 0 ≤ r) (hi : r ≤ 1/4) :
    1 + r^6/64 ≤ cyclic (r^2/2) r := by
  let h := r^2/2
  have a := Rat.mul_le_mul_of_nonneg_left hi lo
  have h0 : 0 ≤ h := by unfold h; have := square_nonneg r; grind
  have h1 : h ≤ 1 := by unfold h; grind
  have z := Rat.mul_nonneg h0 (show 0 ≤ 1/2-2*r by grind)
  have x : r ≤ r+h*(1/2-2*r) := by grind
  have y : r ≤ r+h/2 := by grind
  have b := Rat.mul_le_mul_of_nonneg_right x lo
  have c := Rat.mul_le_mul_of_nonneg_left y (Rat.le_trans lo x)
  have d : 2*h ≤ (r+h*(1/2-2*r))*(r+h/2) := by
    have : 2*h = r*r := by unfold h; grind
    grind
  have bonus0 := bonus h _ h0 h1 d
  rw [← cycleIdentity] at bonus0
  unfold h at bonus0
  grind

end MethodLibrary.Jump

namespace MethodLibrary.RootTest

/-- Integer sign check after clearing powers of five in the rational
certificate for H_12 in the Alexandersson transportation example. -/
theorem negative :
    ((-357481092 : Int)^2 - 41780056 * 12374409432) < 0 := by decide +kernel

theorem refute {P : Prop} (necessary : P →
    0 ≤ ((-357481092 : Int)^2 - 41780056 * 12374409432)) : ¬ P :=
  fun h => (Int.not_le.mpr negative) (necessary h)

end MethodLibrary.RootTest
