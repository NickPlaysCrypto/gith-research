import Factory

/-! Geometric prefixes as finite observations, including the mass at saturation. -/
noncomputable section
namespace CountCaps
open Finset CountLaw
open scoped Classical

variable {I H L : Type} [Fintype I] [Fintype H] {N : ℕ}

def cut (N n : ℕ) : Fin (N+1) := ⟨min n N, by omega⟩
def clip (N : ℕ) (v : I → ℕ) : I → Fin (N+1) := cut N ∘ v
def lift (c : I → Fin (N+1)) : I → ℕ := fun i => (c i).val
def tailTerm (c : Fin (N+1)) (x : ℝ) : ℝ :=
  x ^ c.val * if c.val = N then (1-x)⁻¹ else 1
def cylinder (c : I → Fin (N+1)) (p : I → ℝ) := ∏ i, tailTerm (c i) (p i)
def prior (c : I → Fin (N+1)) (p : I → ℝ) := stop p * cylinder c p

theorem pairSum {A B : Type} {f : A → ℝ} {g : B → ℝ} {x y : ℝ}
    (h : HasSum f x) (k : HasSum g y) (a : ∀ i, 0 ≤ f i) (b : ∀ j, 0 ≤ g j) :
    HasSum (fun z : A × B => f z.1 * g z.2) (x * y) :=
  h.mul k (h.summable.mul_of_nonneg k.summable (fun i => a i) (fun j => b j))

def Tensor (A : Type) [Fintype A] : Prop :=
  ∀ (g : A → ℕ → ℝ) (z : A → ℝ), (∀ i n, 0 ≤ g i n) →
    (∀ i, HasSum (g i) (z i)) →
    HasSum (fun v : A → ℕ => ∏ i, g i (v i)) (∏ i, z i)

theorem tensor (f : I → ℕ → ℝ) (y : I → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) (hs : ∀ i, HasSum (f i) (y i)) :
    HasSum (fun v : I → ℕ => ∏ i, f i (v i)) (∏ i, y i) := by
  revert f y
  change Tensor I
  refine Fintype.induction_empty_option (P := @Tensor) ?_ ?_ ?_ I
  · intro A B _ e ih g z hg hz
    let _ := Fintype.ofEquiv B e.symm
    let E := e.arrowCongr (Equiv.refl ℕ)
    apply E.hasSum_iff.mp
    have he : (fun v : B → ℕ => ∏ i, g i (v i)) ∘ E =
        fun v => ∏ i, g (e i) (v i) := by
      funext v
      change (∏ j, g j (E v j)) = _
      rw [← e.prod_comp (fun j => g j (E v j))]
      simp [E]
    rw [he, ← e.prod_comp z]
    exact ih (g ∘ e) (z ∘ e) (fun i => hg (e i)) (fun i => hz (e i))
  · unfold Tensor; intros; simp
  · intro A _ ih g z hg hz
    let E : (Option A → ℕ) ≃ ℕ × (A → ℕ) := Equiv.piOptionEquivProd
    have ht := ih (g ∘ some) (z ∘ some) (fun i => hg (some i)) (fun i => hz (some i))
    have hpos : ∀ v : A → ℕ, 0 ≤ ∏ i, (g ∘ some) i (v i) := by
      intro v
      apply prod_nonneg
      exact fun i _ => hg (some i) (v i)
    have hh := pairSum (hz none) ht (hg none) hpos
    have eq : (fun v : Option A → ℕ => ∏ i, g i (v i)) =
        (fun x : ℕ × (A → ℕ) => g none x.1 * ∏ i, g (some i) (x.2 i)) ∘ E := by
      funext v
      exact Fintype.prod_option (fun i => g i (v i))
    rw [eq, E.hasSum_iff, Fintype.prod_option]
    exact hh

theorem clippedSeries (c : Fin (N+1)) (x : ℝ) (hx : 0 ≤ x ∧ x < 1) :
    HasSum (fun n => if cut N n = c then x^n else 0) (tailTerm c x) := by
  by_cases hc : c.val = N
  · let f : ℕ → ℝ := fun n => if cut N n = c then x^n else 0
    have hz : ∑ i ∈ range N, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      have : cut N i ≠ c := by
        intro eq
        have he : min i N = c.val := congrArg Fin.val eq
        have := mem_range.mp hi
        omega
      simp [f, this]
    have h : HasSum (fun n => f (n+N)) (tailTerm c x) := by
      have eq (n : ℕ) : cut N (n+N) = c := by simp [cut, Fin.ext_iff, hc]
      simpa only [f, eq, if_true, tailTerm, hc, pow_add, mul_comm] using
        (hasSum_geometric_of_lt_one hx.1 hx.2).mul_left (x^N)
    simpa only [hz, add_zero] using (hasSum_nat_add_iff (f := f) N).mp h
  · have eq : (fun n => if cut N n = c then x^n else 0) =
        (fun n => if n = c.val then x^c.val else 0) := by
      funext n
      have e : cut N n = c ↔ n = c.val := by simp only [cut, Fin.ext_iff]; omega
      simp only [e]
      split <;> simp_all
    rw [eq, tailTerm, if_neg hc, mul_one]
    exact hasSum_ite_eq _ _

theorem cylinderSum (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) :
    HasSum (fun v => if clip N v = c then mon v p else 0) (cylinder c p) := by
  have h := tensor (fun i n => if cut N n = c i then p i ^ n else 0)
    (fun i => tailTerm (c i) (p i)) (by
      intro i n
      split
      · exact pow_nonneg (hp i).1 _
      · exact le_rfl) (fun i => clippedSeries _ _ (hp i))
  apply h.congr_fun
  intro v
  simp only [Fintype.prod_ite_zero, clip, funext_iff, Function.comp_apply, mon]

theorem project [DecidableEq I] (N : ℕ) (p : I → ℝ) (hp : Good p) (G : (I → Fin (N+1)) → ℝ) :
    HasSum (fun v => G (clip N v) * mon v p) (∑ c, G c * cylinder c p) := by
  have h := hasSum_sum (s := univ) (f := fun c v =>
    G c * (if clip N v = c then mon v p else 0)) (a := fun c => G c * cylinder c p)
    (fun c _ => (cylinderSum c p hp).mul_left _)
  apply h.congr_fun
  intro v
  simp [mul_ite]

theorem priorLaw [DecidableEq I] (N : ℕ) (p : I → ℝ) (hp : Good p) (G : (I → Fin (N+1)) → ℝ) :
    HasSum (fun v => G (clip N v) * law p v) (∑ c, G c * prior c p) := by
  simpa only [law, prior, mul_sum, mul_left_comm (stop p), mul_assoc]
    using (project N p hp G).mul_left (stop p)

theorem priorTotal [DecidableEq I] (N : ℕ) (p : I → ℝ) (hp : Good p) :
    (∑ c : I → Fin (N+1), prior c p) = 1 := by
  have h := priorLaw N p hp (fun _ => 1)
  simp only [one_mul] at h
  exact h.unique (normalized p hp)

omit [Fintype I] in
theorem compact (N : ℕ) (u : I → ℕ) (T : Finset (I → ℕ)) (r : T → ℕ) :
    clip N (expand u T r) = clip N (expand u T (lift (clip N r))) := by
  funext i
  by_cases h : ∃ v : T, N ≤ r v ∧ 0 < v.val i
  · obtain ⟨v,hv,hi⟩ := h
    have h1 : N ≤ r v * v.val i := hv.trans (Nat.le_mul_of_pos_right _ hi)
    have h2 : N ≤ lift (clip N r) v * v.val i := by
      simpa [lift, clip, cut, min_eq_right hv] using Nat.le_mul_of_pos_right N hi
    have b1 := le_trans h1 (single_le_sum (f := fun w : T => r w * w.val i)
      (fun _ _ => Nat.zero_le _) (mem_univ v))
    have b2 := le_trans h2 (single_le_sum (f := fun w : T => lift (clip N r) w * w.val i)
      (fun _ _ => Nat.zero_le _) (mem_univ v))
    apply Fin.ext
    change min (u i + ∑ w : T, r w * w.val i) N =
      min (u i + ∑ w : T, lift (clip N r) w * w.val i) N
    omega
  · have eq : ∀ v : T, r v * v.val i = lift (clip N r) v * v.val i := by
      intro v
      by_cases e : v.val i = 0
      · simp [e]
      · have hv : r v < N := lt_of_not_ge (fun hv => h ⟨v,hv,Nat.pos_of_ne_zero e⟩)
        simp [lift, clip, cut, min_eq_left hv.le]
    change cut N (u i + ∑ w : T, r w * w.val i) =
      cut N (u i + ∑ w : T, lift (clip N r) w * w.val i)
    simp_rw [eq]

end CountCaps
