import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a cubic information saving to a flow of bounded potential

Deterministic part of the forward implication in *A Capacity Criterion for
Four-State Potts Reconstruction on Trees*, §§2–3 (O436). The inputs are real
labels, a subadditivity bound, and a saving for each distinct pair of children.
In the paper r = λ², c = 1/1000, and the labels are limiting quadratic posterior
information. The probabilistic origins of the bounds, including the preserved
class of posterior laws in O435 Proposition 3.2, and the converse are separate.

We work directly with nonnegative edge factors of squared norm at most
1/(1+z²). The positive part of the tangent gives such factors by a polynomial
inequality, avoiding a square root in each local division. A single global
normalization sets the ray potential bound to one.
-/

namespace H1Methods.Capacity

variable {V : Type*}

/-- Moment bound (2.8) followed by the two scalar second-moment inequalities.
The value S may include any other summands bounded by subadditivity. -/
theorem pair_saving {p S c x y X Y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x ^ 2 ≤ X) (hY : y ^ 2 ≤ Y)
    (h : p ≤ S - c * (X * y + x * Y)) :
    p ≤ S - c * (x * y * (x + y)) := by
  refine h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hc) _)
  rw [show x * y * (x + y) = x ^ 2 * y + x * y ^ 2 by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hX hy) (mul_le_mul_of_nonneg_left hY hx)

/-- If two indices differ, their pair bound or one involving the third index
controls the whole mixed product. No maximum needs to be attained. -/
theorem mixed_product {s : Finset V} {b : V → ℝ} {D : ℝ}
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i * b j * (b i + b j) ≤ D)
    {i j k : V} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hne : i ≠ j) :
    b i * b j * b k ≤ D := by
  have hx := hb i hi
  have hy := hb j hj
  by_cases h : b k ≤ b i + b j
  · exact (mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)).trans (hpair i hi j hj hne)
  have hkj : k ≠ j := by
    intro he
    rw [he] at h
    exact h (le_add_of_nonneg_left hx)
  have hik : b i ≤ b k := (le_add_of_nonneg_right hy).trans (le_of_not_ge h)
  refine le_trans ?_ (hpair k hk j hj hkj)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hik hy) (le_add_of_nonneg_right hy)
    (hb k hk) (mul_nonneg (hb k hk) hy)

/-- O436 (3.3). Charge the diagonal once and at most D for each ordered triple. -/
theorem cube_sum_bound {s : Finset V} {b : V → ℝ} {D : ℝ}
    (hb : ∀ i ∈ s, 0 ≤ b i) (hD : 0 ≤ D)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i * b j * (b i + b j) ≤ D) :
    (∑ i ∈ s, b i) ^ 3 ≤ (∑ i ∈ s, b i ^ 3) + (s.card : ℝ) ^ 3 * D := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, b i * b j * b k := by
      rw [pow_succ, sq, Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        ((if i = j then if i = k then b i ^ 3 else 0 else 0) + D) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        Finset.sum_le_sum fun k hk => ?_
      by_cases hij : i = j
      · subst j
        by_cases hik : i = k
        · subst k
          simp only [if_true]
          rw [← sq, ← pow_succ]
          exact le_add_of_nonneg_right hD
        · rw [if_pos rfl, if_neg hik, zero_add, mul_assoc, mul_comm (b i) (b i * b k)]
          exact mixed_product hb hpair hi hk hi hik
      · rw [if_neg hij, zero_add]
        exact mixed_product hb hpair hi hj hk hij
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have diag : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          if i = j then if i = k then b i ^ 3 else 0 else 0) = ∑ i ∈ s, b i ^ 3 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp [hi]
        · intro j _ hji
          simp [Ne.symm hji]
      rw [diag]
      ring

/-- Adding this cubic changes a purely branching loss into a loss even on a ray. -/
def correct (K x : ℝ) : ℝ := x + K * x ^ 3

/-- Absorb the mixed terms in the pair saving, including empty and unary sums. -/
theorem correct_sum {s : Finset V} {b : V → ℝ} {p K c : ℝ}
    (hp : 0 ≤ p) (hb : ∀ i ∈ s, 0 ≤ b i) (hc : 0 < c) (hK : 0 ≤ K)
    (hsmall : K * (s.card : ℝ) ^ 3 ≤ c)
    (hs : p ≤ ∑ i ∈ s, b i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      p ≤ (∑ k ∈ s, b k) - c * (b i * b j * (b i + b j))) :
    correct K p ≤ ∑ i ∈ s, correct K (b i) := by
  let D := ((∑ i ∈ s, b i) - p) / c
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr hs) hc.le
  have he : D * c = (∑ i ∈ s, b i) - p := div_mul_cancel₀ _ hc.ne'
  have hmix : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i * b j * (b i + b j) ≤ D := by
    intro i hi j hj hne
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact le_sub_comm.mpr (hpair i hi j hj hne)
  have hcube := (pow_le_pow_left₀ hp hs 3).trans (cube_sum_bound hb hD hmix)
  unfold correct
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hcube hK, mul_le_mul_of_nonneg_right hsmall hD, he]

/-- The uniform loss coefficient when the original information is at most M. -/
noncomputable def loss (K r M : ℝ) : ℝ :=
  K * (1 - r ^ 2) / (1 + K * M ^ 2) ^ 3

theorem loss_pos {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hr1 : r < 1) (M : ℝ) :
    0 < loss K r M := by
  have h : 0 < 1 - r ^ 2 := by nlinarith
  exact div_pos (mul_pos hK h) (by positivity)

theorem correct_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : 0 ≤ correct K x :=
  add_nonneg hx (mul_nonneg hK (pow_nonneg hx 3))

/-- O436 (3.4) on a single edge. The exact cubic deficit has factor r − r³. -/
theorem correct_edge {K r M x : ℝ} (hK : 0 < K) (hr : 0 < r) (hr1 : r < 1)
    (hx : 0 ≤ x) (hxM : x ≤ M) :
    correct K (r * x) ≤ r * (1 - loss K r M * correct K x ^ 2) * correct K x := by
  have hupper : correct K x ≤ (1 + K * M ^ 2) * x := by
    unfold correct
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxM 2)
      (mul_nonneg hK.le hx)
    linarith only [h]
  have hcube := pow_le_pow_left₀ (correct_nonneg hK.le hx) hupper 3
  have hscaled := mul_le_mul_of_nonneg_left hcube (loss_pos hK hr hr1 M).le
  have hd : 0 < (1 + K * M ^ 2) ^ 3 := by positivity
  have hid : loss K r M * (1 + K * M ^ 2) ^ 3 = K * (1 - r ^ 2) :=
    div_mul_cancel₀ _ hd.ne'
  rw [mul_pow, ← mul_assoc, hid] at hscaled
  have h := mul_le_mul_of_nonneg_left hscaled hr.le
  unfold correct at *
  linarith only [h]

/-- The clipped tangent is nonnegative even for large labels. Its squared
bound is equivalent to the reciprocal square-root bound in (3.1). -/
theorem tangent_sq (t : ℝ) :
    (max 0 (1 - t)) ^ 2 * (1 + 2 * t) ≤ 1 := by
  rcases le_total 1 t with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    norm_num
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hsharp := mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - 2 * t by linarith)
    linarith only [hsharp]

/-- Normalize the corrected label once for the entire tree. -/
noncomputable def label (K r M x : ℝ) : ℝ :=
  Real.sqrt (2 * loss K r M) * correct K x

theorem label_nonneg {K r M x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    0 ≤ label K r M x :=
  mul_nonneg (Real.sqrt_nonneg _) (correct_nonneg hK hx)

theorem label_pos {K r M x : ℝ} (hK : 0 < K) (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    0 < label K r M x := by
  have h := loss_pos hK hr hr1 M
  unfold label correct
  positivity

/-- Turn a domination by a sum into exact conservation without increasing
any edge factor. A zero parent requires no division. -/
theorem split_sum {s : Finset V} {r z : ℝ} {w a : V → ℝ}
    (hz : 0 ≤ z) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ^ 2 * (1 + a i ^ 2) ≤ 1)
    (hs : z ≤ ∑ i ∈ s, r * w i * a i) :
    ∃ d : V → ℝ, z = (∑ i ∈ s, r * d i * a i) ∧
      ∀ i ∈ s, 0 ≤ d i ∧ d i ^ 2 * (1 + a i ^ 2) ≤ 1 := by
  rcases hz.eq_or_lt with hz0 | hzpos
  · refine ⟨fun _ => 0, by simp [← hz0], ?_⟩
    intro i _
    simp
  let S := ∑ i ∈ s, r * w i * a i
  have hS : 0 < S := hzpos.trans_le hs
  have ht := div_nonneg hz hS.le
  have ht1 : z / S ≤ 1 := (div_le_one hS).mpr hs
  refine ⟨fun i => (z / S) * w i, ?_, ?_⟩
  · calc
      z = z / S * (∑ i ∈ s, r * w i * a i) := (div_mul_cancel₀ z hS.ne').symm
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi
    obtain ⟨hw0, hw1⟩ := hw i hi
    have hd := mul_nonneg ht hw0
    refine ⟨hd, le_trans ?_ hw1⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd (mul_le_of_le_one_left hw0 ht1) 2) (by positivity)

/-- Local conservation from the subadditive and pairwise posterior bounds.
The output d is normalized by r, so the actual edge multiplier is r*d. -/
theorem local_split {s : Finset V} {m : V → ℝ} {p r M K c : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hK : 0 < K)
    (hsmall : K * (s.card : ℝ) ^ 3 ≤ c) (hp : 0 ≤ p)
    (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ M)
    (hs : p ≤ ∑ i ∈ s, r * m i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      p ≤ (∑ k ∈ s, r * m k) - c * (r * m i * (r * m j) * (r * m i + r * m j))) :
    ∃ d : V → ℝ, label K r M p = (∑ i ∈ s, r * d i * label K r M (m i)) ∧
      ∀ i ∈ s, 0 ≤ d i ∧ d i ^ 2 * (1 + label K r M (m i) ^ 2) ≤ 1 := by
  let δ := loss K r M
  let w := fun i => max 0 (1 - δ * correct K (m i) ^ 2)
  have hδ : 0 < δ := loss_pos hK hr hr1 M
  refine split_sum (w := w) (label_nonneg hK.le hp) ?_ ?_
  · intro i _
    refine ⟨le_max_left _ _, ?_⟩
    have h : label K r M (m i) ^ 2 = 2 * (δ * correct K (m i) ^ 2) := by
      change (Real.sqrt (2 * δ) * correct K (m i)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    rw [h]
    exact tangent_sq _
  · have hsum := correct_sum (b := fun i => r * m i) hp
      (fun i hi => mul_nonneg hr.le (hm i hi).1) hc hK.le hsmall hs hpair
    unfold label
    refine (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi0, hiM⟩ := hm i hi
    have h := correct_edge hK hr hr1 hi0 hiM
    have hclip := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1 - δ * correct K (m i) ^ 2))
        hr.le) (correct_nonneg hK.le hi0)
    exact (mul_le_mul_of_nonneg_left (h.trans hclip) (Real.sqrt_nonneg _)).trans_eq (by
      dsimp only [w, δ]
      ring)

/-- A single path estimate with a residual term. Only inequalities up to the
specified horizon are needed, so a finite path need not extend to a ray. -/
theorem telescope {g a : ℕ → ℝ} (n : ℕ)
    (h : ∀ k < n, a k ^ 2 + g (k + 1) ^ 2 ≤ g k ^ 2) :
    (∑ k ∈ Finset.range n, a k ^ 2) + g n ^ 2 ≤ g 0 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact (add_le_add_right (h n n.lt_succ_self) _).trans
      (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

/-- Summability is explicit because the real total sum alone would be zero
by convention for a nonsummable series. -/
theorem ray_bound {g a : ℕ → ℝ} (hg : g 0 = 1)
    (h : ∀ k, a k ^ 2 + g (k + 1) ^ 2 ≤ g k ^ 2) :
    Summable (fun k => a k ^ 2) ∧ (∑' k, a k ^ 2) ≤ 1 := by
  have hb : ∀ n, (∑ k ∈ Finset.range n, a k ^ 2) ≤ 1 := by
    intro n
    have hn := telescope (a := a) (g := g) n (fun k _ => h k)
    rw [hg, one_pow] at hn
    exact (le_add_of_nonneg_right (sq_nonneg (g n))).trans hn
  exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hb,
    Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hb⟩

/-- Product of the last n edge factors, following the parent map backwards. -/
def gain (parent : V → V) (d : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 1
  | n + 1, v => gain parent d n (parent v) * d (parent v) v

/-- A vertex value denotes the mass on its incoming edge. At the root it
denotes the total mass. No assumption of a regular tree or infinite degree
of continuation at any vertex is needed. -/
def Admissible (children : V → Finset V) (root : V) (r : ℝ) (θ : V → ℝ) : Prop :=
  (∀ v, 0 ≤ θ v) ∧
  (∀ v, θ v = ∑ i ∈ children v, θ i) ∧
  ∀ path : ℕ → V, path 0 = root → (∀ k, path (k + 1) ∈ children (path k)) →
    Summable (fun k => (θ (path (k + 1)) / r ^ (k + 1)) ^ 2) ∧
    (∑' k, (θ (path (k + 1)) / r ^ (k + 1)) ^ 2) ≤ 1

/-- O436 Lemma 3.1 with normalized local splitting coefficients. Parent and
depth identities are required only on actual edges. -/
theorem flow_of_split {children : V → Finset V} {parent : V → V} {depth : V → ℕ}
    {root : V} {r : ℝ} {z : V → ℝ} (hr : 0 < r) (hroot : depth root = 0)
    (hedge : ∀ v, ∀ i ∈ children v, parent i = v ∧ depth i = depth v + 1)
    (hz : ∀ v, 0 ≤ z v)
    (hs : ∀ v, ∃ d : V → ℝ, z v = (∑ i ∈ children v, r * d i * z i) ∧
      ∀ i ∈ children v, 0 ≤ d i ∧ d i ^ 2 * (1 + z i ^ 2) ≤ 1) :
    ∃ θ : V → ℝ, Admissible children root r θ ∧ θ root = z root := by
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice hs
  -- Clamp factors on nonedges, on which no constraint was imposed.
  let e := fun v i => max 0 (d v i)
  have hnonneg : ∀ n v, 0 ≤ gain parent e n v := by
    intro n
    induction n with
    | zero => intro v; simp [gain]
    | succ n ih =>
      intro v
      exact mul_nonneg (ih (parent v)) (le_max_left _ _)
  let g := fun v => gain parent e (depth v) v
  have hg0 : g root = 1 := by simp [g, hroot, gain]
  have hstep : ∀ v, ∀ i ∈ children v, g i = g v * d v i := by
    intro v i hi
    obtain ⟨hp, hdep⟩ := hedge v i hi
    unfold g
    rw [hdep, gain, hp]
    exact congrArg (fun x => gain parent e (depth v) v * x) (max_eq_right ((hd v).2 i hi).1)
  let θ := fun v => r ^ depth v * (g v * z v)
  refine ⟨θ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    exact mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (hnonneg _ _) (hz v))
  · intro v
    change r ^ depth v * (g v * z v) = _
    rw [(hd v).1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [θ]
    rw [(hedge v i hi).2, hstep v i hi, pow_succ]
    ring
  · intro path hstart hpath
    have hdepth : ∀ k, depth (path k) = k := by
      intro k
      induction k with
      | zero => rw [hstart, hroot]
      | succ n ih => rw [(hedge _ _ (hpath n)).2, ih]
    refine ray_bound (g := fun k => g (path k)) (a := fun k =>
      θ (path (k + 1)) / r ^ (k + 1)) (by rw [hstart, hg0]) ?_
    intro k
    dsimp only [θ]
    rw [hdepth, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne'), hstep _ _ (hpath k)]
    have h := mul_le_mul_of_nonneg_left ((hd (path k)).2 _ (hpath k)).2
      (sq_nonneg (g (path k)))
    linarith only [h]
  · simp [θ, hroot, hg0]

/-- The first inequality covers the empty and one-child cases. No choice of
a pair attaining the maximum in (3.2) is needed. -/
def PairBounds (s : Finset V) (c p : ℝ) (b : V → ℝ) : Prop :=
  p ≤ (∑ i ∈ s, b i) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      p ≤ (∑ k ∈ s, b k) - c * (b i * b j * (b i + b j))

/-- For every subset of children, F records its combined first moment and
Y its second moment. The last line is precisely the scalar input (2.8) for
adding one conditionally independent branch. -/
def ProductEstimate [DecidableEq V] (s : Finset V) (c p : ℝ) (b : V → ℝ) : Prop :=
  ∃ F Y : Finset V → ℝ, F ∅ = 0 ∧ F s = p ∧ (∀ i ∈ s, F {i} = b i) ∧
    (∀ t ⊆ s, 0 ≤ F t ∧ F t ^ 2 ≤ Y t) ∧
    ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
      F (insert i t) ≤ F {i} + F t - c * (Y {i} * F t + F {i} * Y t)

/-- Keep a loss obtained on one subset while attaching all remaining children. -/
theorem extend_loss [DecidableEq V] {s t : Finset V} {F : Finset V → ℝ} {b : V → ℝ}
    {L : ℝ} (ht : t ⊆ s) (hbase : F t ≤ (∑ i ∈ t, b i) - L)
    (hadd : ∀ i ∈ s, ∀ u ⊆ s, i ∉ u → F (insert i u) ≤ b i + F u) :
    F s ≤ (∑ i ∈ s, b i) - L := by
  have hall : F ((s \ t) ∪ t) ≤ (∑ i ∈ (s \ t) ∪ t, b i) - L := by
    refine Finset.induction_on' (s \ t)
      (motive := fun u => F (u ∪ t) ≤ (∑ i ∈ u ∪ t, b i) - L) ?_ ?_
    · simpa using hbase
    · intro i u hi hu hiu ih
      obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
      have hnot := Finset.notMem_union.mpr ⟨hiu, hit⟩
      have hsub := Finset.union_subset (hu.trans Finset.sdiff_subset) ht
      rw [Finset.insert_union, Finset.sum_insert hnot, add_sub_assoc]
      exact (hadd i his _ hsub hnot).trans (add_le_add_right ih _)
  rwa [Finset.sdiff_union_of_subset ht] at hall

/-- Apply the two-branch estimate first to any specified pair, before adding
the other branches. This avoids any comparability hypothesis on the labels. -/
theorem product_to_pairs [DecidableEq V] {s : Finset V} {c p : ℝ} {b : V → ℝ}
    (hc : 0 ≤ c) (h : ProductEstimate s c p b) : PairBounds s c p b := by
  obtain ⟨F, Y, he, hp, hb, hm, hprod⟩ := h
  have hone : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
      F (insert i t) ≤ b i + F t - c * (b i * F t * (b i + F t)) := by
    intro i hi t ht hit
    obtain ⟨hx, hX⟩ := hm {i} (Finset.singleton_subset_iff.mpr hi)
    obtain ⟨hy, hY⟩ := hm t ht
    rw [← hb i hi]
    exact pair_saving hc hx hy hX hY (hprod i hi t ht hit)
  have hadd : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → F (insert i t) ≤ b i + F t := by
    intro i hi t ht hit
    have hx : 0 ≤ b i := (hm _ (Finset.singleton_subset_iff.mpr hi)).1.trans_eq (hb i hi)
    have hy := (hm t ht).1
    exact (hone i hi t ht hit).trans (sub_le_self _ (by positivity))
  rw [← hp]
  constructor
  · simpa using extend_loss (F := F) (b := b) (L := 0) (Finset.empty_subset s)
      (by simp [he]) hadd
  · intro i hi j hj hne
    refine extend_loss (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) ?_ hadd
    rw [Finset.sum_pair hne]
    simpa only [hb j hj] using
      hone i hi {j} (Finset.singleton_subset_iff.mpr hj) (by simp [hne])

/-- Pass to the limit separately for each pair. Only the child first moments
and the parent first moment have to converge. -/
theorem limit_pairs {s : Finset V} {c p : ℝ} {b : V → ℝ} {x : ℕ → ℝ} {y : ℕ → V → ℝ}
    (hx : Filter.Tendsto x Filter.atTop (nhds p))
    (hy : ∀ i ∈ s, Filter.Tendsto (fun n => y n i) Filter.atTop (nhds (b i)))
    (h : ∀ n, PairBounds s c (x n) (y n)) : PairBounds s c p b := by
  have hsum := tendsto_finsetSum (f := fun i n => y n i) (a := b) s hy
  refine ⟨le_of_tendsto_of_tendsto' hx hsum (fun n => (h n).1), ?_⟩
  intro i hi j hj hij
  have hprod := ((hy i hi).mul (hy j hj)).mul ((hy i hi).add (hy j hj))
  exact le_of_tendsto_of_tendsto' hx
    (hsum.sub ((tendsto_const_nhds (x := c)).mul hprod)) (fun n => (h n).2 i hi j hj hij)

/-- Deterministic version of the forward implication. The result gives the
actual root mass for any fixed K small enough for the whole tree. -/
theorem flow_of_pairs {children : V → Finset V} {parent : V → V} {depth : V → ℕ}
    {root : V} {m : V → ℝ} {r M K c : ℝ}
    (hroot : depth root = 0)
    (hedge : ∀ v, ∀ i ∈ children v, parent i = v ∧ depth i = depth v + 1)
    (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hK : 0 < K)
    (hsmall : ∀ v, K * ((children v).card : ℝ) ^ 3 ≤ c)
    (hm : ∀ v, 0 ≤ m v ∧ m v ≤ M)
    (hs : ∀ v, PairBounds (children v) c (m v) (fun i => r * m i)) :
    ∃ θ : V → ℝ, Admissible children root r θ ∧ θ root = label K r M (m root) := by
  refine flow_of_split (z := fun v => label K r M (m v)) hr hroot hedge
    (fun v => label_nonneg hK.le (hm v).1) ?_
  intro v
  exact local_split hr hr1 hc hK (hsmall v) (hm v).1 (fun i _ => hm i) (hs v).1 (hs v).2

/-- Starting with finite-depth experiments, pass to the limiting information
and construct a positive flow with uniformly bounded potential on every ray.

For the four-state application take M = 3, c = 1/1000 and r = λ². Channel
scaling supplies the singleton identities inside ProductEstimate. Data
processing supplies antitonicity, and persistence of information at the root
supplies the positive lower bound ε. No limiting posterior measure is needed. -/
theorem flow_of_experiments [DecidableEq V] {children : V → Finset V}
    {parent : V → V} {depth : V → ℕ} {root : V} {B : ℕ} {r c M ε : ℝ}
    {m : ℕ → V → ℝ} (hroot : depth root = 0)
    (hedge : ∀ v, ∀ i ∈ children v, parent i = v ∧ depth i = depth v + 1)
    (hB : 0 < B) (hbranch : ∀ v, (children v).card ≤ B)
    (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hm : ∀ n v, 0 ≤ m n v) (hM : ∀ v, m 0 v ≤ M)
    (hmono : ∀ v, Antitone (fun n => m n v))
    (hinfo : 0 < ε) (hpersist : ∀ n, ε ≤ m n root)
    (hstep : ∀ n v, ProductEstimate (children v) c (m (n + 1) v) (fun i => r * m n i)) :
    ∃ θ : V → ℝ, Admissible children root r θ ∧ 0 < θ root := by
  let l := fun v => ⨅ n, m n v
  have hbdd : ∀ v, BddBelow (Set.range (fun n => m n v)) := by
    intro v
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hm n v
  have hlim : ∀ v, Filter.Tendsto (fun n => m n v) Filter.atTop (nhds (l v)) :=
    fun v => tendsto_atTop_ciInf (hmono v) (hbdd v)
  have hl : ∀ v, 0 ≤ l v ∧ l v ≤ M := by
    intro v
    exact ⟨ge_of_tendsto' (hlim v) (fun n => hm n v),
      (ciInf_le (hbdd v) 0).trans (hM v)⟩
  have hpair : ∀ v, PairBounds (children v) c (l v) (fun i => r * l i) := by
    intro v
    refine limit_pairs (x := fun n => m (n + 1) v) (y := fun n i => r * m n i)
      ((hlim v).comp (Filter.tendsto_add_atTop_nat 1)) ?_
      (fun n => product_to_pairs hc.le (hstep n v))
    intro i _
    exact tendsto_const_nhds.mul (hlim i)
  let K := c / (B : ℝ) ^ 3
  have hK : 0 < K := div_pos hc (pow_pos (Nat.cast_pos.mpr hB) 3)
  have hsmall : ∀ v, K * ((children v).card : ℝ) ^ 3 ≤ c := by
    intro v
    have hcard : ((children v).card : ℝ) ≤ B := Nat.cast_le.mpr (hbranch v)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3)
      hK.le).trans_eq ?_
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_pos.mpr hB).ne')
  obtain ⟨θ, hadm, hmass⟩ := flow_of_pairs hroot hedge hr hr1 hc hK hsmall hl hpair
  refine ⟨θ, hadm, ?_⟩
  rw [hmass]
  exact label_pos hK hr hr1 (hinfo.trans_le (ge_of_tendsto' (hlim root) hpersist))

/-! ## Supplying the moment inequalities from finite laws

O435 (3.5) and (3.6) bound permutation averages that already include the
likelihood factor. Here Q denotes that averaged integrand, so the two outside
laws are independent. The actual polynomial inequalities and the identification
of those averages with the posterior statistics are inputs to this interface.
-/

variable {I J : Type*}

/-- Finite expectation. Normalization is explicit at the points that need it. -/
def mean (s : Finset I) (w f : I → ℝ) : ℝ := ∑ i ∈ s, w i * f i

theorem mean_mono {s : Finset I} {w f g : I → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, f i ≤ g i) :
    mean s w f ≤ mean s w g :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem mean_add (s : Finset I) (w f g : I → ℝ) :
    mean s w (fun i => f i + g i) = mean s w f + mean s w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (s : Finset I) (w f g : I → ℝ) :
    mean s w (fun i => f i - g i) = mean s w f - mean s w g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_left (s : Finset I) (w f : I → ℝ) (k : ℝ) :
    mean s w (fun i => k * f i) = k * mean s w f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_right (s : Finset I) (w f : I → ℝ) (k : ℝ) :
    mean s w (fun i => f i * k) = mean s w f * k := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem mean_const {s : Finset I} {w : I → ℝ} (hw : ∑ i ∈ s, w i = 1) (k : ℝ) :
    mean s w (fun _ => k) = k := by
  rw [mean, ← Finset.sum_mul, hw, one_mul]

/-- The second-moment hypothesis in ProductEstimate holds by weighted variance. -/
theorem mean_sq {s : Finset I} {w : I → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (A : I → ℝ) :
    mean s w A ^ 2 ≤ mean s w (fun i => A i ^ 2) := by
  let m := mean s w A
  have h := mean_mono (f := fun i => 2 * m * A i - m ^ 2)
    (g := fun i => A i ^ 2) hw (fun i _ => by nlinarith [sq_nonneg (A i - m)])
  rw [mean_sub, mean_left, mean_const hs] at h
  dsimp only [m] at h
  linarith only [h]

/-- Integrating (3.6) preserves the expectation sign without requiring either
H or H' to be pointwise nonnegative. -/
theorem preserve_sign {s : Finset I} {t : Finset J} {w H G : I → ℝ} {v H' G' : J → ℝ}
    {Q : I → J → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (hH : 0 ≤ mean s w H) (hG : 0 ≤ mean s w G)
    (hH' : 0 ≤ mean t v H') (hG' : 0 ≤ mean t v G')
    (hQ : ∀ i ∈ s, ∀ j ∈ t, H i * G' j + G i * H' j ≤ Q i j) :
    0 ≤ mean s w (fun i => mean t v (Q i)) := by
  refine le_trans ?_ (mean_mono (f := fun i =>
    mean t v (fun j => H i * G' j + G i * H' j)) hw
    (fun i hi => mean_mono hv (hQ i hi)))
  simp only [mean_add, mean_left, mean_right]
  exact add_nonneg (mul_nonneg hH hG') (mul_nonneg hG hH')

/-- Integrate (3.5) before dropping the signed terms. This yields exactly the
mixed second-moment loss used in ProductEstimate, with generic coefficient c. -/
theorem product_moment {s : Finset I} {t : Finset J} {w A F H : I → ℝ} {v B F' H' : J → ℝ}
    {Q : I → J → ℝ} {c : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (hs : ∑ i ∈ s, w i = 1) (ht : ∑ j ∈ t, v j = 1)
    (hH : 0 ≤ mean s w H) (hF : 0 ≤ mean s w F)
    (hH' : 0 ≤ mean t v H') (hF' : 0 ≤ mean t v F')
    (hQ : ∀ i ∈ s, ∀ j ∈ t, Q i j ≤ A i + B j - H i * F' j - F i * H' j -
      c * (A i * B j * (A i + B j))) :
    mean s w (fun i => mean t v (Q i)) ≤ mean s w A + mean t v B -
      c * (mean s w (fun i => A i ^ 2) * mean t v B +
        mean s w A * mean t v (fun j => B j ^ 2)) := by
  let R := fun i j => A i + B j - H i * F' j - F i * H' j -
    c * (A i ^ 2 * B j + A i * B j ^ 2)
  have h : ∀ i ∈ s, ∀ j ∈ t, Q i j ≤ R i j := by
    intro i hi j hj
    exact (hQ i hi j hj).trans_eq (by unfold R; ring)
  refine (mean_mono (g := fun i => mean t v (R i)) hw
    (fun i hi => mean_mono hv (h i hi))).trans ?_
  dsimp only [R]
  simp only [mean_sub, mean_add, mean_const ht, mean_const hs, mean_left, mean_right]
  linarith only [mul_nonneg hH hF', mul_nonneg hF hH']

/-- O436 p. 2. At r = 1 the constant information 3 satisfies the product
hypothesis at every depth of a unary tree, for any choice of c. Conservation
then forces constant flow along the ray, and summability forces zero mass. -/
theorem unit_ray (c : ℝ) :
    (∀ v : ℕ, ProductEstimate {v + 1} c 3 (fun _ => 1 * 3)) ∧
    (∀ θ : ℕ → ℝ, Admissible (fun v => {v + 1}) 0 1 θ → θ 0 = 0) := by
  constructor
  · intro v
    let F := fun t : Finset ℕ => if t = ∅ then (0 : ℝ) else 3
    refine ⟨F, fun t => F t ^ 2, by simp [F], by simp [F], ?_, ?_, ?_⟩
    · intro i _
      simp [F]
    · intro t _
      refine ⟨?_, le_rfl⟩
      unfold F
      split <;> norm_num
    · intro i hi t ht hit
      rcases Finset.subset_singleton_iff.mp ht with h | h
      · subst t
        simp [F]
      · exact (hit (h.symm ▸ hi)).elim
  · intro θ h
    have hconst : ∀ n, θ n = θ 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn : θ n = θ (n + 1) := by simpa using h.2.1 n
        exact hn.symm.trans ih
    have hs := (h.2.2 (fun n => n) rfl (by simp)).1
    have hc : Summable (fun _ : ℕ => θ 0 ^ 2) := by
      simpa only [one_pow, div_one, hconst] using hs
    exact sq_eq_zero_iff.mp ((summable_const_iff _).mp hc)

end H1Methods.Capacity
