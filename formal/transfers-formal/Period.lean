import Goh

/-! Periodic first differences for a union of dilating intervals.
The blocks and the two initial cardinalities come from @Mapika's example.
The closure argument and the infinite progression below extend that example. -/

namespace LTS.Period
open LTS.Goh.Blocks
open scoped Pointwise

/-- A common displacement after T, expressed without subtraction on naturals. -/
def Drift (T : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → f (x + T) + f y = f x + f (y + T)

theorem Drift.repeat_drop {T x k : ℕ} {f : ℕ → ℕ} (h : Drift T f)
    (hx : 0 < x) (drop : f (x+1) + k = f x) (n : ℕ) :
    f (x + n*T + 1) + k = f (x + n*T) := by
  induction n with
  | zero => simpa using drop
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm _ T 1]
    have e := h (x+n*T+1) (x+n*T) (by omega) (by omega)
    omega

/-- The interval [t·lo, t·hi] is sampled at multiples of step. A common grid
D works for every endpoint, including endpoints chosen by intersection. -/
structure Ray (D T : ℕ) where
  lo : ℕ
  hi : ℕ
  step : ℕ
  start : 0 < lo
  pos : 0 < step
  left : D ∣ lo
  right : D ∣ hi
  divides : step ∣ T * D

variable {D T : ℕ}

def Ray.eval (b : Ray D T) (t : ℕ) : Block :=
  ⟨t*b.lo - 1, t*b.hi, b.step, b.pos⟩

def Ray.meet (a b : Ray D T) : Ray D T where
  lo := max a.lo b.lo
  hi := min a.hi b.hi
  step := a.step.lcm b.step
  start := lt_of_lt_of_le a.start (le_max_left _ _)
  pos := Nat.lcm_pos a.pos b.pos
  left := by rw [max_def]; split <;> first | exact a.left | exact b.left
  right := by rw [min_def]; split <;> first | exact a.right | exact b.right
  divides := Nat.lcm_dvd a.divides b.divides

lemma Ray.eval_meet (a b : Ray D T) (t : ℕ) :
    (a.meet b).eval t = (a.eval t).meet (b.eval t) := by
  simp only [Ray.meet, eval, Block.meet, Nat.sub_max_sub_right,
    Nat.mul_max_mul_left, Nat.mul_min_mul_left]

private lemma shift_low (b : Ray D T) (t : ℕ) (ht : 0 < t) :
    ((t+T)*b.lo-1)/b.step = T*b.lo/b.step + (t*b.lo-1)/b.step := by
  rw [Nat.add_comm t, Nat.add_mul, Nat.add_sub_assoc (Nat.mul_pos ht b.start)]
  exact Nat.add_div_of_dvd_right (b.divides.trans (Nat.mul_dvd_mul_left T b.left))

private lemma shift_high (b : Ray D T) (t : ℕ) :
    ((t+T)*b.hi)/b.step = T*b.hi/b.step + (t*b.hi)/b.step := by
  rw [Nat.add_comm t, Nat.add_mul]
  exact Nat.add_div_of_dvd_right (b.divides.trans (Nat.mul_dvd_mul_left T b.right))

theorem Ray.drift (b : Ray D T) : Drift T (fun t => (b.eval t).elems.card) := by
  intro x y hx hy
  simp only [Block.card_elems, Block.size, eval]
  by_cases h : b.lo ≤ b.hi
  · have ordered (t : ℕ) : (t*b.lo-1)/b.step ≤ t*b.hi/b.step :=
      Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left t h))
    have a := ordered x
    have c := ordered y
    have e := ordered (x+T)
    have f := ordered (y+T)
    have u := shift_low b x hx
    have v := shift_low b y hy
    have w := shift_high b x
    have z := shift_high b y
    omega
  · have empty (t : ℕ) (ht : 0 < t) : t*b.hi/b.step - (t*b.lo-1)/b.step = 0 := by
      have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) ht
      exact Nat.sub_eq_zero_of_le (Nat.div_le_div_right (by omega))
    rw [empty x hx, empty y hy, empty (x+T) (by omega), empty (y+T) (by omega)]

def unionAt (bs : List (Ray D T)) (t : ℕ) := cover (bs.map fun b => b.eval t)

lemma inter_unionAt (a : Ray D T) (bs : List (Ray D T)) (t : ℕ) :
    (a.eval t).elems ∩ unionAt bs t = unionAt (bs.map a.meet) t := by
  induction bs with
  | nil => simp [unionAt, cover]
  | cons b bs ih =>
    unfold unionAt at *
    simp only [List.map_cons, cover, Finset.inter_union_distrib_left, ih,
      Ray.eval_meet, Block.elems_meet]

/-- Inclusion-exclusion preserves the same drift period. No disjointness,
sorted order, nonempty intersections or distinctness assumptions. -/
theorem union_drift (bs : List (Ray D T)) : Drift T (fun t => (unionAt bs t).card) := by
  suffices ∀ n (cs : List (Ray D T)), cs.length ≤ n →
      Drift T (fun t => (unionAt cs t).card) from this bs.length bs le_rfl
  intro n
  induction n with
  | zero =>
    intro cs h
    have e : cs = [] := by simpa using h
    subst cs
    simp [Drift, unionAt, cover]
  | succ n ih =>
    rintro (_ | ⟨b,cs⟩) len
    · simp [Drift, unionAt, cover]
    simp only [List.length_cons, Nat.succ_le_succ_iff] at len
    intro x y hx hy
    have h₁ := b.drift x y hx hy
    have h₂ := ih cs len x y hx hy
    have h₃ := ih (cs.map b.meet) (by simpa) x y hx hy
    have add (t : ℕ) : (unionAt (b::cs) t).card + (unionAt (cs.map b.meet) t).card =
        (b.eval t).elems.card + (unionAt cs t).card := by
      rw [← inter_unionAt]
      exact Finset.card_union_add_card_inter _ _
    have a := add x
    have c := add y
    have e := add (x+T)
    have f := add (y+T)
    dsimp only at h₁ h₂ h₃ ⊢
    omega

def period : ℕ := 3234886069054640220495275
def start : ℕ := 924253162587040062998649

theorem ten : realSet.card = 10 := by
  rw [realSet, Finset.card_image_of_injective]
  decide
  exact Nat.cast_injective

theorem period_lcm : period = seed.lcm id := by decide

private lemma alignedEndpoints {a : ℕ} (ha : a ∈ multipliers) :
    24 ∣ shift+301*a ∧ 24 ∣ shift+517*a ∧ 24*max a 1 ∣ period*24 := by
  simp only [multipliers, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide

def family : List (Ray 24 period) :=
  multipliers.attach.map fun a =>
    ⟨shift+301*a.val, shift+517*a.val, 24*max a.val 1,
     by unfold shift; positivity, Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one
       (le_max_right _ _)), (alignedEndpoints a.property).1, (alignedEndpoints a.property).2.1,
       (alignedEndpoints a.property).2.2⟩

noncomputable def productCount (h : ℕ) := ((h • realSet) * realSet).card

theorem product_drift : Drift period productCount := by
  have eq (t : ℕ) (ht : 0 < t) : productCount t = (unionAt family t).card := by
    rw [productCount, cardinality t ht, ← count_cover]
    rfl
  intro x y hx hy
  rw [eq x hx, eq y hy, eq (x+period) (by omega), eq (y+period) (by omega)]
  exact union_drift family x y hx hy

/-- All first differences repeat, including any other as yet unknown drops. -/
theorem first_difference (h : ℕ) (hh : 0 < h) :
    (productCount (h+period+1) : ℤ) - productCount (h+period) =
    (productCount (h+1) : ℤ) - productCount h := by
  rw [Nat.add_right_comm h period 1]
  have eq := product_drift (h+1) h (by omega) hh
  omega

lemma first_drop : productCount (start+1) + 7 = productCount start := by
  have c₀ : productCount start = 82576450023294683720152026 :=
    (cardinality start (by decide)).trans before
  have c₁ : productCount (start+1) = 82576450023294683720152019 :=
    (cardinality (start+1) (by decide)).trans after
  exact (congrArg (· + 7) c₁).trans c₀.symm

/-- The same fixed ten-element set loses exactly seven products at every
index in this progression. -/
theorem seven (n : ℕ) :
    productCount (start + n*period + 1) + 7 = productCount (start + n*period) :=
  product_drift.repeat_drop (by decide) first_drop n

theorem arbitrarily_late (N : ℕ) :
    ∃ h > N, (((h+1) • realSet) * realSet).card + 7 = ((h • realSet) * realSet).card := by
  exact ⟨start + N*period, by unfold start period; omega, seven N⟩

end LTS.Period
