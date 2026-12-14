import H1Methods.Switch.Amplify
import H1Methods.Switch.Seed

/-! Uniform correction for both presentations. This section is conditional
on an explicit finite permutation obstruction of the auxiliary presentation.
Both the obstruction and the source-family hypotheses remain explicit. -/
noncomputable section
namespace Switch.Repair
open Equiv Switch.Amplify Switch.Presentation Switch.Seed Letter

variable {κ ι J : Type} {δ ε : ℝ}

/-- For any finite permutation assignment passing every seed relator to
accuracy strictly better than δ, some named generator fixes a δ-fraction. -/
def Obstruction (S : Set (FreeGroup κ)) (δ : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] (p : κ → Perm A),
    (∀ r ∈ S, move (FreeGroup.lift p r) < δ) → ∃ k, δ ≤ 1 - move (p k)

variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
variable {S : Set (FreeGroup κ)} {R : Set (FreeGroup (Option ι))}

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem lift_diagonal (p : κ → Perm A) (k : ℕ) (r : FreeGroup κ) :
    FreeGroup.lift (diagonal k ∘ p) r = diagonal k (FreeGroup.lift p r) := by
  have e : FreeGroup.lift (diagonal k ∘ p) = (diagonal k).comp (FreeGroup.lift p) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun e r

theorem amplified (h : Obstruction S δ) (p : κ → Perm A)
    (hp : ∀ r ∈ S, move (FreeGroup.lift p r) ≤ ε) (k : ℕ) (_hk : 0 < k) :
    δ ≤ (k : ℝ)*ε ∨ ∃ i, δ ≤ (1 - move (p i))^k := by
  by_cases he : δ ≤ (k : ℝ)*ε
  · exact Or.inl he
  have hh : ∀ r ∈ S, move (FreeGroup.lift (diagonal k ∘ p) r) < δ := by
    intro r hr
    rw [lift_diagonal]
    exact lt_of_le_of_lt ((move_diagonal_le _ _).trans
      (mul_le_mul_of_nonneg_left (hp r hr) (Nat.cast_nonneg _))) (lt_of_not_ge he)
  obtain ⟨i,hi⟩ := h _ _ hh
  simp only [Function.comp_apply,move_diagonal,sub_sub_cancel] at hi
  exact Or.inr ⟨i,hi⟩

local notation "L" => Letter (ι ⊕ κ) J
local notation "a" => Letter.x (ι:=ι ⊕ κ) (J:=J) none
variable {j : Bool} {f : Letter (ι ⊕ κ) J → Perm A}

/-- The worst relator defect, with no bound on the length of the input words. -/
def Near (R : Set (FreeGroup (Option ι))) (S : Set (FreeGroup κ)) (j : Bool)
    (f : L → Perm A) (ε : ℝ) : Prop :=
  ∀ r ∈ rels (mix R S) j J, move (FreeGroup.lift f r) ≤ ε

omit [Nonempty A] in
theorem seed_near (hn : Near R S j f ε) (r : FreeGroup κ) (hr : r ∈ S) :
    move (FreeGroup.lift ((f ∘ x) ∘ right) r) ≤ ε := by
  have he := hn _ (.input (liftWord right r) (Or.inr ⟨r,hr,rfl⟩))
  rw [map_input] at he
  have e : FreeGroup.lift f ∘ FreeGroup.of = f := by funext i; simp
  rw [e,eval_lift] at he
  exact he

omit [Nonempty A] in
theorem links (hn : Near R S j f ε) (i : ι ⊕ κ) :
    hamming ((f (t i))⁻¹ * f (x (some i)) * f (t i)) (f a) ≤ ε := by
  rw [hamming_move]
  simpa only [map_mul,map_inv,FreeGroup.lift_apply_of] using hn _ (.link i)

theorem length_close (u v : Perm A) (h : hamming u v ≤ ε) :
    move v - ε ≤ move u ∧ move u ≤ move v + ε := by
  have h₁ := hamming_tri u v 1
  have h₂ := hamming_tri v u 1
  rw [hamming_symm v u] at h₂
  unfold move
  constructor <;> linarith

theorem link_bounds (hn : Near R S j f ε) (i : ι ⊕ κ) :
    move (f a) - ε ≤ move (f (x (some i))) ∧ move (f (x (some i))) ≤ move (f a) + ε := by
  have h := length_close _ _ (links hn i)
  rwa [move_conj] at h

theorem central (obs : Obstruction S δ) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 ≤ ε) (hn : Near R S j f ε) :
    move (f a) ≤ ε + ε * (1 - Real.log δ) / δ := by
  apply marked_bound (fun i : κ => move (f (x (some (.inr i)))))
    (hamming_le_one _ _) he hd hd' (fun i => (link_bounds hn _).1) (fun i => hamming_le_one _ _)
  exact amplified obs _ (seed_near hn)

def correct {G : Type} [Group G] (j : Bool) (f : L → G) : L → G
  | t i => f (t i)
  | w => f w
  | z => if j then f w else 1
  | extra l => f (extra l)
  | _ => 1

theorem exact_correction {G : Type} [Group G] (j : Bool) (f : L → G) :
    Valid (mix R S) j (correct j f) := by
  constructor
  · have e : FreeGroup.lift (correct j f ∘ x) = 1 := by
      apply FreeGroup.ext_hom; intro i; simp [correct]
    intro r _; simp [e]
  all_goals cases j <;> simp [correct]

def rate (δ : ℝ) : ℝ := 15 + 8 * (1 - Real.log δ) / δ

/-- A single explicit retraction repairs all input presentations, both
choices of the switch and all finite permutation degrees. -/
theorem linear_repair (obs : Obstruction S δ) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 ≤ ε) (hn : Near R S j f ε) :
    Valid (mix R S) j (correct j f) ∧
      ∀ l, hamming (f l) (correct j f l) ≤ rate δ * ε := by
  have ha := central obs hd hd' he hn
  have ha₀ : 0 ≤ move (f a) := hamming_nonneg _ _
  have hb : move (f b) ≤ 2 * move (f a) + ε := by
    apply next_move
    rw [hamming_move]
    simpa only [double,map_mul,map_inv,FreeGroup.lift_apply_of] using hn _ .ab
  have hc : move (f c) ≤ 2 * move (f b) + ε := by
    apply next_move
    rw [hamming_move]
    simpa only [double,map_mul,map_inv,FreeGroup.lift_apply_of] using hn _ .bc
  have hd'' : move (f d) ≤ 2 * move (f c) + ε := by
    apply next_move
    rw [hamming_move]
    simpa only [double,map_mul,map_inv,FreeGroup.lift_apply_of] using hn _ .cd
  have rate_bound : 8 * move (f a) + 7 * ε ≤ rate δ * ε := by
    rw [rate,add_mul,div_mul_eq_mul_div,show 8 * (1 - Real.log δ) * ε =
      8 * (ε * (1 - Real.log δ)) by ring, mul_div_assoc]
    linarith
  refine ⟨exact_correction _ _,fun l => le_trans ?_ rate_bound⟩
  cases l with
  | x i =>
    change move (f (x i)) ≤ _
    cases i with
    | none => linarith
    | some i => linarith [(link_bounds hn i).2]
  | b => change move (f b) ≤ _; linarith
  | c => change move (f c) ≤ _; linarith
  | d => change move (f d) ≤ _; linarith
  | z =>
    cases j
    · have h : hamming (f z) (f b) ≤ ε := by
        rw [hamming_move]; simpa using hn _ .two
      change move (f z) ≤ _
      linarith [(length_close _ _ h).2]
    · have h : hamming (f w) (f z) ≤ ε := by
        rw [hamming_move]; simpa using hn _ .two
      change hamming (f z) (f w) ≤ _
      rw [hamming_symm]
      linarith
  | t i | w | extra _ => simp only [correct,hamming_self]; linarith

end Switch.Repair
