import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Certificates for excluding signed sums near a residue

For positive modulus m and nonnegative tolerance e, a certificate rules out
every choice of plus or minus on a finite list whose sum, after adding an
offset b, is congruent to an integer in [-e,e]. A leaf uses the triangle
inequality after multiplying the congruence by a suggested integer weight.
A split uses a zero-based column index among the remaining terms. No solver
output or external computation enters the proof.

Use `ModCut.run_eq` to reduce checks to natural number operations and
`ModCut.sound` to obtain the contradiction. All weights may be signed.
-/

namespace ModCut

inductive Tree where
  | leaf (weight : ℤ)
  | split (index : ℕ) (minus plus : Tree)

def distance (m x : ℤ) := min (x % m) (m - x % m)

def radius (m w : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => distance m (w*x) + radius m w xs

def check (m e : ℤ) : Tree → ℤ → List ℤ → Bool
  | .leaf w, b, xs => decide (|w| * e + radius m w xs < distance m (w*b))
  | .split i l r, b, xs =>
    match xs.drop i with
    | [] => false
    | x :: tail =>
      let rest := xs.take i ++ tail
      check m e l (b-x) rest && check m e r (b+x) rest

end ModCut

namespace ModCut

/-- The number s is a sum in which each entry is used with either sign. -/
def Signs : List ℤ → ℤ → Prop
  | [], s => s = 0
  | x :: xs, s => Signs xs (s-x) ∨ Signs xs (s+x)

theorem Signs.add {xs ys : List ℤ} {s t : ℤ} (h : Signs xs s) (g : Signs ys t) :
    Signs (xs ++ ys) (s+t) := by
  induction xs generalizing s with
  | nil => rw [Signs] at h; simpa [h]
  | cons x xs ih =>
    rw [List.cons_append, Signs]
    rw [Signs] at h
    rcases h with h|h
    · left; rw [show s+t-x = (s-x)+t by ring]; exact ih h
    · right; rw [show s+t+x = (s+x)+t by ring]; exact ih h

theorem Signs.scale {xs : List ℤ} {s : ℤ} (a : ℤ) (h : Signs xs s) :
    Signs (xs.map (fun x => x*a)) (s*a) := by
  induction xs generalizing s with
  | nil => rw [Signs] at h; simp [Signs,h]
  | cons x xs ih =>
    rw [Signs] at h
    rw [List.map_cons, Signs, ← sub_mul, ← add_mul]
    exact h.imp ih ih

lemma move {x s : ℤ} (p t : List ℤ) (h : Signs (p ++ x::t) s) :
    Signs (p++t) (s-x) ∨ Signs (p++t) (s+x) := by
  induction p generalizing s with
  | nil => exact h
  | cons y p ih =>
    rw [List.cons_append, Signs] at h
    simp only [List.cons_append, Signs]
    rcases h with h|h
    · rcases ih h with h|h
      · exact .inl (.inl (by rwa [show s-x-y = s-y-x by ring]))
      · exact .inr (.inl (by rwa [show s+x-y = s-y+x by ring]))
    · rcases ih h with h|h
      · exact .inl (.inr (by rwa [show s-x+y = s+y-x by ring]))
      · exact .inr (.inr (by rwa [show s+x+y = s+y+x by ring]))

lemma residue {m : ℤ} (hm : 0 < m) (x : ℤ) :
    ∃ v, x ≡ v [ZMOD m] ∧ |v| ≤ distance m x := by
  have h₁ := Int.emod_nonneg x hm.ne'
  have h₂ := Int.emod_lt_of_pos x hm
  by_cases h : x % m ≤ m - x % m
  · exact ⟨x % m, (Int.mod_modEq _ _).symm, by rw [abs_of_nonneg h₁,distance,min_eq_left h]⟩
  · refine ⟨x % m - m, (Int.mod_modEq x m).symm.trans ?_, ?_⟩
    · rw [Int.modEq_iff_dvd,show x%m-m-x%m = -m by ring]; simp
    · rw [abs_of_neg (by omega),distance,min_eq_right (by omega)]; omega

lemma distance_le {m x y : ℤ} (hm : 0 < m) (h : x ≡ y [ZMOD m]) :
    distance m x ≤ |y| := by
  change x % m = y % m at h
  rw [distance,h]
  have ht := Int.emod_lt_of_pos y hm
  by_cases hp : 0 ≤ y
  · rw [abs_of_nonneg hp]
    by_cases hy : y < m
    · rw [Int.emod_eq_of_lt hp hy]; omega
    · omega
  · rw [abs_of_neg (by omega : y < 0)]
    by_cases hy : -m ≤ y
    · have hh : y % m = y + m := by
        rw [← Int.add_mul_emod_self_right y 1 m,one_mul,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · omega

lemma lift_signs {m s : ℤ} (hm : 0 < m) (w : ℤ) {xs : List ℤ} (h : Signs xs s) :
    ∃ v, w*s ≡ v [ZMOD m] ∧ |v| ≤ radius m w xs := by
  induction xs generalizing s with
  | nil =>
    rw [Signs] at h
    exact ⟨0,by simp [h],by simp [radius]⟩
  | cons x xs ih =>
    obtain ⟨a,ha,ba⟩ := residue hm (w*x)
    rw [Signs] at h
    rw [radius]
    rcases h with h|h
    · obtain ⟨v,hv,bv⟩ := ih h
      exact ⟨a+v,by simpa only [← mul_add,add_sub_cancel] using ha.add hv,
        (abs_add_le _ _).trans (add_le_add ba bv)⟩
    · obtain ⟨v,hv,bv⟩ := ih h
      refine ⟨v-a, by simpa only [← mul_sub,add_sub_cancel_right] using hv.sub ha,?_⟩
      rw [add_comm]
      exact (abs_sub _ _).trans (add_le_add bv ba)

/-- A successful certificate contradicts any actual approximate signed solution. -/
theorem sound {m e b s r : ℤ} (hm : 0 < m) (t : Tree) (xs : List ℤ)
    (ok : check m e t b xs = true) (hs : Signs xs s)
    (hr : |r| ≤ e) (eq : b+s ≡ r [ZMOD m]) : False := by
  induction t generalizing b s xs with
  | leaf w =>
    rw [check,decide_eq_true_eq] at ok
    obtain ⟨v,hv,bv⟩ := lift_signs hm w hs
    have hh : w*b ≡ w*r-v [ZMOD m] := by
      simpa only [← mul_sub, add_sub_cancel_right] using (eq.mul_left w).sub hv
    apply (not_lt_of_ge (distance_le hm hh |>.trans ?_)) ok
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) bv
  | split i l u il iu =>
    rw [check] at ok
    have hp := List.take_append_drop i xs
    cases hd : xs.drop i with
    | nil => simp [hd] at ok
    | cons x tail =>
      rw [hd] at hp
      rw [← hp] at hs
      simp only [hd,Bool.and_eq_true] at ok
      rcases move _ _ hs with h|h
      · exact iu _ ok.2 h (by rwa [show b+x+(s-x) = b+s by ring])
      · exact il _ ok.1 h (by rwa [show b-x+(s+x) = b+s by ring])
end ModCut

namespace ModCut

/-! The kernel can evaluate remainder and subtraction directly on naturals.
The signed offset and branch order stay exactly the same. -/
def dist (m w : ℕ) (x : ℤ) :=
  let r := (w*x.natAbs)%m
  min r (m-r)

def rad (m w : ℕ) : List ℤ → ℕ
  | [] => 0
  | x::xs => dist m w x + rad m w xs

def run (m e : ℕ) : Tree → ℤ → List ℤ → Bool
  | .leaf w, b, xs => decide (w.natAbs*e + rad m w.natAbs xs < dist m w.natAbs b)
  | .split i l r, b, xs =>
    match xs.drop i with
    | [] => false
    | x :: tail =>
      let rest := xs.take i ++ tail
      run m e l (b-x) rest && run m e r (b+x) rest

lemma distance_neg {m : ℤ} (hm : 0 < m) (x : ℤ) : distance m (-x) = distance m x := by
  have aux (v : ℤ) : distance m (-v) ≤ distance m v := by
    obtain ⟨z,h,hz⟩ := residue hm v
    have he := distance_le hm h.neg
    rw [abs_neg] at he
    exact he.trans hz
  exact le_antisymm (aux x) (by simpa using aux (-x))

lemma cast_dist {m : ℤ} (hm : 0 < m) (w x : ℤ) :
    (dist m.natAbs w.natAbs x : ℤ) = distance m (w*x) := by
  have hma : 0 < m.natAbs := by omega
  have he := Nat.mod_lt (w.natAbs*x.natAbs) hma
  have mn (a b : ℕ) : ((min a b : ℕ) : ℤ) = min (a:ℤ) (b:ℤ) := by omega
  unfold dist
  dsimp only
  rw [mn,Int.natCast_sub he.le,Int.natCast_mod,← Int.natAbs_mul,Int.natCast_natAbs,
    Int.natAbs_of_nonneg hm.le]
  change distance m |w*x| = _
  rcases le_or_gt 0 (w*x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,distance_neg hm]

lemma cast_rad {m : ℤ} (hm : 0 < m) (w : ℤ) (xs : List ℤ) :
    (rad m.natAbs w.natAbs xs : ℤ) = radius m w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [rad,radius,Int.natCast_add,cast_dist hm,ih]

/-- The cheaper natural-number evaluation has exactly the same acceptance criterion. -/
theorem run_eq {m e : ℤ} (hm : 0 < m) (he : 0 ≤ e) (t : Tree) (b : ℤ) (xs : List ℤ) :
    run m.natAbs e.natAbs t b xs = check m e t b xs := by
  induction t generalizing b xs with
  | leaf w =>
    rw [run,check]
    apply decide_eq_decide.mpr
    rw [← Int.ofNat_lt,Int.natCast_add,Int.natCast_mul,Int.natAbs_of_nonneg he,
      Int.natCast_natAbs,cast_rad hm,cast_dist hm]
  | split i l r ih il =>
    rw [run,check]
    cases xs.drop i with
    | nil => rfl
    | cons x tail => simp only [ih,il]
end ModCut
