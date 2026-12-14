import H1Methods

/-! Downstream checks using only the library's public import. -/

open H1Methods Polynomial

namespace ConstraintExample

-- On (1,x,y,xy), observe the linearized residual xy - 1.
def lift (p : ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (1, p.1, p.2, p.1 * p.2)

def observe : (ℤ × ℤ × ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun v := v.2.2.2 - v.1
  map_add' u v := by simp; abel
  map_smul' a v := by simp [mul_sub]

def dir : ℤ × ℤ × ℤ × ℤ := (0, 0, 0, 1)

example : observe (Constraint.correct observe dir (lift (2, 3))) = 0 :=
  Constraint.vanishes (L := observe) (b := dir) (by rfl) _

-- Neither sample (2,1) nor (3,1) lies on xy = 1.
example :
    ∑ i ∈ Finset.range 2, (if i = 0 then (2 : ℤ) else -1) •
      Constraint.correct observe dir (lift (if i = 0 then (2, 1) else (3, 1))) =
      lift (1, 1) := by
  apply Constraint.interpolate lift (fun p => p.1 * p.2 - 1) observe dir
    (fun _ => rfl) (Finset.range 2) (fun i => if i = 0 then 2 else -1)
    (fun i => if i = 0 then (2, 1) else (3, 1))
  · rfl
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rfl

end ConstraintExample

section
variable {A : Type*} [Ring A] (e : A) (he : e * e = e)

-- The nine low positive coefficients disappear, even for operator coefficients.
include he in
example {i : ℕ} (h₀ : 0 < i) (h : i < 10) :
    (BitFilter.gate (C e + X) 10 10).coeff i = 0 := by
  rw [BitFilter.low_coeff he h, if_neg h₀.ne']

end

-- In the ordinary square the coefficient is 2 + p². Marking the first
-- degree isolates exactly the p² contribution, for any integer p.
example (p : ℤ) :
    let f : ℤ[X] := 1 + C p * X + X ^ 2
    ((Marking.mark f * f.map C).coeff 2).coeff 1 = p ^ 2 := by
  intro f
  rw [Marking.isolate f f 1 1, pow_two]
  simp [f, coeff_X_pow, coeff_one]

-- The first two layers of the perturbation are cancelled over ℤ.
example {i : ℕ} (hi : i < 3) :
    let Q : (Module.End ℤ (ℤ × ℤ × ℤ × ℤ))[X] := 1
    (∑ x ∈ Finset.range 2, (if x = 0 then (2 : ℤ) else -1) •
      (((Marking.mark (BitFilter.gate (C (Constraint.correct ConstraintExample.observe
        ConstraintExample.dir) + X) 3 3) * Q.map C).coeff (i+0)).coeff i)
          (ConstraintExample.lift (if x = 0 then (2, 1) else (3, 1)))) =
      if i = 0 then ConstraintExample.lift (1, 1) else 0 := by
  intro Q
  apply Assembly.recover_marked ConstraintExample.observe ConstraintExample.dir
    ConstraintExample.lift (fun p => p.1 * p.2 - 1) (by rfl) (fun _ => rfl)
    (Finset.range 2) (fun x => if x = 0 then 2 else -1)
    (fun x => if x = 0 then (2, 1) else (3, 1)) (1, 1) (by rfl) _ Q
    (j := 0) (by simp [Q]) hi
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rfl

example {R : Type*} [CommRing R] [CharP R 2] (x u : WittVector 2 R) :
    x.coeff 0 ^ 8 ∣ (x ^ 5 * u).coeff 1 :=
  WittEnergy.pow_mul_coeff_dvd x u 5 1

example : (1 + 2 * (4 : ℝ)) ^ (Real.log 2 / Real.log 3) ≤ (2 : ℝ) ^ 2 :=
  MixedDescent.rank_switch (m := 4) (r := 2) (by decide)

-- At the endpoint, a single infinite ray admits no positive root mass.
example (θ : ℕ → ℝ) (ht : Capacity.Admissible (fun v => {v + 1}) 0 1 θ) :
    θ 0 = 0 :=
  (Capacity.unit_ray 1).2 θ ht

-- Recenter at z/2. At the center z itself the basic bound has zero margin.
open scoped RealInnerProductSpace in
example {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (v : ι → E) (z : E) (hz : ‖z‖ = 1)
    (hn : ∀ i ∈ s, ‖v i‖ = 1) (hc : ∀ i ∈ s, 1 / 2 ≤ ⟪v i, z⟫)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ 0) :
    s.card ≤ 4 := by
  have h := Cap.scaled_occupancy v hz (a := 1/2) (b := 0) (by norm_num)
    (by norm_num) (by norm_num) hn hc hp
  have : (s.card : ℝ) ≤ 4 := by linarith
  exact_mod_cast this

example {R : Type*} [CommRing R] [IsDomain R] {z : R} (hz : IsPrimitiveRoot z 27) :
    Amplification.gauss 27 z = (3 : ℕ) * Amplification.gauss 3 (z ^ 9) :=
  Amplification.gauss_lift (p := 3) (n := 3) (by decide) (by decide) (by decide) hz

-- Synchronize totals without synchronizing the positions of the cuts.
example : Balance.run 0 [(true, false), (true, false), (false, true), (false, true)] = 0 :=
  (Balance.balanced_iff _).2 (by decide)

-- Distinct zero positions cannot produce the same marked ternary word.
example (x y : Fin 7 → ZMod 3) (hy : ∀ k, y k ≠ 2) (hx : x 0 = 0)
    (e : ∀ k, x k - (if k = 0 then 1 else 0) = y k - (if k = 3 then 1 else 0)) :
    False := (by decide : (0 : Fin 7) ≠ 3) (Crossings.decode x y hy 0 3 hx e).1

-- Corrections of magnitude at most five preserve fibers at spacing eleven.
example {α : Type} (b : α → ℤ) (σ : α → Fin 3 → ℤ) (δ : Fin 3 → ℤ)
    (ht : ∀ x y, b x = b y → σ x = σ y)
    (hb : ∀ x, |∑ i, σ x i * δ i| ≤ 5) (x y : α) :
    TiedSums.moved b σ δ 11 x = TiedSums.moved b σ δ 11 y ↔ b x = b y :=
  TiedSums.same_fiber ht hb (by decide) x y

-- No single ordering of the right side was assumed in advance.
example (L R : Finset (Fin 6)) (hl : 4 ≤ L.card) (hr : 6 ≤ R.card) :
    ∃ (p : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)),
      S.card = 2 ∧ S ⊆ L ∧ S.image p ⊆ R ∧ 4 ≤ (R \ S.image p).card := by
  obtain ⟨p,S,hs,ha,hb,_,hc,_⟩ := Reserve.bridge L R 1 2 hl hr
  exact ⟨p,S,hs,ha,hb,hc⟩

-- A single binary block covers all 2^30 possible targets in order 45.
example (x : ℕ) (hx : x < 1073741824) :
    ∃ M : Matrix (Fin 45) (Fin 45) ℤ, BinaryRows.binary M ∧ M.det = ↑x :=
  Walsh.interval 2 x hx

-- 1626 moves are necessary, above the proposed integer upper bound of 1616.
example (w : List (Equiv.Perm (ZMod 53))) (hw : ∀ s ∈ w, s ∈ Travel.generators 53 26)
    (hd : ∀ x, w.prod x = 2*x) : 1626 ≤ w.length :=
  Travel.doubling_bound (m := 26) rfl (by decide) (by decide) w hw hd

-- At slope 1/2 the two reported ratio intervals are separated by 0.9604.
-- The interval enclosures and nonzero denominators are inputs.
example (φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ) (V B : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : SignedTransfer.loss φ V 1 ≠ 0) (h2 : SignedTransfer.loss φ V 2 ≠ 0)
    (hi : 96049/100000 ≤ SignedTransfer.signal φ V B 1 / SignedTransfer.loss φ V 1)
    (lo : SignedTransfer.signal φ V B 2 / SignedTransfer.loss φ V 2 ≤ 96032/100000) :
    False := by
  rw [SignedTransfer.two_state_ratio φ V B 1 2 h1 h2] at hi
  linarith

-- A rank-one factor preserving the marked boundary also preserves the
-- normalized current at the rescaled argument whenever both counts are nonzero.
example {A : Type*} [Ring A] [Algebra ℝ A] {φ : A →ₗ[ℝ] ℝ} {P R S V B : A}
    {a b z : ℝ} (unit : φ 1 = 1) (split : ∀ X Y, φ (X * P * Y) = φ X * φ Y)
    (hr : RankOneTransfer.Resolvent (z*a) V R)
    (hs : RankOneTransfer.Resolvent z (V * RankOneTransfer.update a b P) S)
    (hab : a+b = 1) (hR : φ R ≠ 0) (hS : φ S ≠ 0) :
    RankOneTransfer.current φ S (B * RankOneTransfer.update a b P) / φ S =
    RankOneTransfer.current φ R B / φ R := by
  obtain ⟨hg, hi, _⟩ := RankOneTransfer.joint unit split hr hs B
  rw [hab, one_mul] at hg
  rw [div_eq_div_iff hS hR, hi]
  linear_combination -(RankOneTransfer.current φ R B) * hg

-- A single lower bound on the growth factors controls every signed tail.
example {x g rr rl lr ll : ℕ → ℝ} {c : ℝ} (hg : ∀ i, 0 < g i) (lo : ∀ i, c ≤ g i)
    (pos : ∀ i, 0 ≤ rr i ∧ 0 ≤ rl i ∧ 0 ≤ lr i ∧ 0 ≤ ll i)
    (jump : ∀ i, x (i+1) - x i = (rl i - lr i) / g i)
    (drop : ∀ i, g i - g (i+1) = (rr i + rl i + lr i + ll i) / g i) (n : ℕ) :
    ∑' i, ‖x (n+i+1) - x (n+i)‖ ≤ g n - c := by
  have h (i : ℕ) : ‖x (i+1) - x i‖ ≤ g i - g (i+1) := by
    obtain ⟨ha, hr, hl, hd⟩ := pos i
    rw [jump, drop]
    exact SignedBudget.ports ha hr hl hd (hg i)
  exact (SignedBudget.tail h lo n).2

-- One row, 20 ordinary columns and a million marked-block repetitions.
example :
    109 * SignedTransfer.signal HoneycombStrip.readout
      (HoneycombStrip.filled * HoneycombStrip.column ^ 20)
      (HoneycombStrip.marked * HoneycombStrip.column ^ 20) 1000000 =
    30 * SignedTransfer.loss HoneycombStrip.readout
      (HoneycombStrip.filled * HoneycombStrip.column ^ 20) 1000000 :=
  HoneycombStrip.strip_law 20 1000000

example {m : ℕ → ℝ} (h : MomentSquare.Box m) :
    ¬ MomentSquare.Represents (fun i => m (i+2)) 6 :=
  (MomentSquare.exclusions h).2.2

example {ι : Type*} {F z : ℂ} {J A B K : ι → ℂ}
    (hF : 16/5 < ‖F‖) (hz : ‖z‖ ≤ 5/16) (h : CommonZero.Controlled F z J A B K) :
    ‖1 - F*z‖ ≤ 10 * ‖CommonZero.theta z K‖ := by
  exact (CommonZero.isolate hF hz h).2.1.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
