import Words

/-! Infinite sums for arbitrary finite products of geometric count laws. -/
noncomputable section
namespace CountLaw
open Finset CountWords
open scoped Classical

variable {I H L : Type} [Fintype I] [Fintype H]

def Good (p : I → ℝ) := ∀ i, 0 ≤ p i ∧ p i < 1
def mon (v : I → ℕ) (p : I → ℝ) := ∏ i, p i ^ v i
def stop (p : I → ℝ) := ∏ i, (1 - p i)
def law (p : I → ℝ) (v : I → ℕ) := stop p * mon v p
def observe (a : (I → ℕ) → L) (g : L → ℝ) (p : I → ℝ) :=
  ∑' v, g (a v) * law p v

theorem monGeo (p : I → ℝ) (hp : Good p) :
    HasSum (fun v => mon v p) ((stop p)⁻¹) := by
  refine Fintype.induction_empty_option
    (P := fun A _ => ∀ x : A → ℝ, Good x → HasSum (fun v => mon v x) ((stop x)⁻¹))
    ?_ ?_ ?_ I p hp
  · intro A B _ e ih p hp
    let _ := Fintype.ofEquiv B e.symm
    let E := e.arrowCongr (Equiv.refl ℕ)
    apply (E.hasSum_iff).mp
    have eq : stop p = stop (p ∘ e) := (e.prod_comp (fun i => 1-p i)).symm
    rw [eq]
    have he : (fun v => mon v p) ∘ E = fun v => mon v (p ∘ e) := by
      funext v
      change (∏ j, p j ^ (E v) j) = _
      rw [← e.prod_comp (fun j => p j ^ (E v) j)]
      simp [E, mon, Function.comp]
    rw [he]
    exact ih _ (fun i => hp (e i))
  · intro p hp
    simp [mon, stop]
  · intro A _ ih p hp
    let E : (Option A → ℕ) ≃ ℕ × (A → ℕ) := Equiv.piOptionEquivProd
    have h := hasSum_geometric_of_lt_one (hp none).1 (hp none).2
    have ht := ih (fun i => p (some i)) (fun i => hp (some i))
    have hh := h.mul ht (h.summable.mul_of_nonneg ht.summable
      (fun n => pow_nonneg (hp none).1 n)
      (fun v => prod_nonneg (fun i _ => pow_nonneg (hp (some i)).1 (v i))))
    have eq : (fun v => mon v p) =
        (fun x : ℕ × (A → ℕ) => p none ^ x.1 * mon x.2 (p ∘ some)) ∘ E := by
      funext v
      exact Fintype.prod_option (fun i => p i ^ v i)
    rw [eq, E.hasSum_iff]
    simpa only [stop, Fintype.prod_option, mul_inv, Function.comp_def] using hh

theorem normalized (p : I → ℝ) (hp : Good p) : HasSum (law p) 1 := by
  have hs : 0 < stop p := prod_pos (fun i _ => sub_pos.mpr (hp i).2)
  have h := (monGeo p hp).mul_left (stop p)
  rw [mul_inv_cancel₀ hs.ne'] at h
  exact h

theorem monSmall (p : I → ℝ) (hp : Good p) (v : I → ℕ) (hv : v ≠ 0)
    (q : ℝ) (hq : ∀ i, p i ≤ q) : 0 ≤ mon v p ∧ mon v p ≤ q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v i := Nat.pos_of_ne_zero hi
  have h0 : ∀ j ∈ (univ : Finset I), 0 ≤ p j ^ v j :=
    fun j _ => pow_nonneg (hp j).1 _
  refine ⟨prod_nonneg h0, ?_⟩
  calc
    _ ≤ ∏ j ∈ ({i} : Finset I), p j ^ v j :=
      prod_le_prod_of_subset_of_le_one (subset_univ _) h0
        (fun j _ _ => pow_le_one₀ (hp j).1 (hp j).2.le)
    _ ≤ p i := by
      rw [prod_singleton]
      exact pow_le_of_le_one (hp i).1 (hp i).2.le hpos.ne'
    _ ≤ _ := hq i

theorem monGood (p : I → ℝ) (hp : Good p) (v : I → ℕ) (hv : v ≠ 0) :
    0 ≤ mon v p ∧ mon v p < 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  constructor
  · exact prod_nonneg (fun j _ => pow_nonneg (hp j).1 _)
  have h0 : ∀ j ∈ (univ : Finset I), 0 ≤ p j ^ v j :=
    fun j _ => pow_nonneg (hp j).1 _
  refine lt_of_le_of_lt (prod_le_prod_of_subset_of_le_one
    (subset_univ ({i} : Finset I)) h0 (fun j _ _ => pow_le_one₀ (hp j).1 (hp j).2.le)) ?_
  rw [prod_singleton]
  exact pow_lt_one₀ (hp i).1 (hp i).2 hi

def expand (u : I → ℕ) (T : Finset (I → ℕ)) (r : T → ℕ) : I → ℕ :=
  fun i => u i + ∑ v : T, r v * v.val i

theorem factor (u : I → ℕ) (T : Finset (I → ℕ)) (r : T → ℕ) (p : I → ℝ) :
    mon (expand u T r) p = mon u p * mon r (fun v : T => mon v.val p) := by
  unfold mon expand
  simp_rw [pow_add, prod_mul_distrib, ← prod_pow_eq_pow_sum, ← prod_pow]
  congr 1
  rw [prod_comm]
  simp_rw [← pow_mul, mul_comm (r _)]

def den (T : Finset (I → ℕ)) (p : I → ℝ) := ∏ v ∈ T, (1-mon v p)
def piece (u : I → ℕ) (T : Finset (I → ℕ)) (p : I → ℝ) :=
  stop p * mon u p * (den T p)⁻¹

theorem coneSum (u : I → ℕ) (T : Finset (I → ℕ)) (hn : ∀ v ∈ T, v ≠ 0)
    (p : I → ℝ) (hp : Good p) :
    HasSum (fun r => law p (expand u T r)) (piece u T p) := by
  let x : T → ℝ := fun v => mon v.val p
  have hx : Good x := fun v => monGood p hp _ (hn _ v.property)
  have he : stop x = den T p := prod_coe_sort T (fun v => 1-mon v p)
  have h := (monGeo x hx).mul_left (stop p * mon u p)
  rw [he] at h
  simpa only [law, factor, piece, mul_assoc, x] using h

def code (u : H → I → ℕ) (T : H → Finset (I → ℕ)) (a : Σ h, T h → ℕ) :=
  expand (u a.1) (T a.1) a.2

theorem integrate (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ h v, v ∈ T h → v ≠ 0) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (g : L → ℝ) (p : I → ℝ) (hp : Good p) :
    observe a g p = ∑ h, g (j h) * piece (u h) (T h) p := by
  let E := Equiv.ofBijective _ hb
  let f := fun y => g (a (E y)) * law p (E y)
  have eq (h : H) (r : T h → ℕ) :
      f ⟨h,r⟩ = g (j h) * law p (expand (u h) (T h) r) := by
    change g (a (expand (u h) (T h) r)) * _ = _
    rw [hj]
    rfl
  have hs (h : H) : HasSum (fun r => f ⟨h,r⟩) (g (j h) * piece (u h) (T h) p) := by
    simp_rw [eq h]
    exact (coneSum _ _ (hn h) p hp).mul_left _
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_sigma_of_nonneg (fun y => norm_nonneg (f y))).2
    exact ⟨fun h => (hs h).summable.norm, (hasSum_fintype _).summable⟩
  unfold observe
  rw [← E.tsum_eq (fun v => g (a v) * law p v)]
  change ∑' y, f y = _
  rw [hf.tsum_sigma, tsum_fintype]
  exact sum_congr rfl (fun h _ => (hs h).tsum_eq)

end CountLaw
