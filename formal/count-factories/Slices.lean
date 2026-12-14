import Caps

/-! The branch for a capped observation has an explicit finite expansion with
the original set of possible periods. No conditional division at endpoints. -/
noncomputable section
namespace CountSlices
open Finset CountLaw CountCaps CountFactory
open scoped Classical

variable {I H L : Type} [Fintype I] [Fintype H] {N : ℕ}

def live (c : I → Fin (N+1)) : Finset I := univ.filter (fun i => (c i).val = N)
def missing (U : Finset I) (p : I → ℝ) := ∏ i ∈ U, (1-p i)
def free (T : Finset (I → ℕ)) (b : T → Fin (N+1)) : Finset (I → ℕ) :=
  T.filter (fun v => ∃ h : v ∈ T, (b ⟨v,h⟩).val = N)
def base (u : I → ℕ) (T : Finset (I → ℕ)) (b : T → Fin (N+1)) :=
  expand u T (lift b)
def shift {N : ℕ} (v : I → ℕ) := v - lift (clip N v)

theorem splitCylinder (c : I → Fin (N+1)) (p : I → ℝ) :
    cylinder c p = mon (lift c) p * (missing (live c) p)⁻¹ := by
  simp only [cylinder, tailTerm, prod_mul_distrib, mon, lift, live, missing, prod_filter,
    ← prod_inv_distrib]
  simp [apply_ite Inv.inv]

theorem splitPeriods (T : Finset (I → ℕ)) (b : T → Fin (N+1)) (p : I → ℝ) :
    cylinder b (fun v : T => mon v.val p) =
      mon (lift b) (fun v : T => mon v.val p) * (den (free T b) p)⁻¹ := by
  rw [splitCylinder]
  have eq : missing (live b) (fun v : T => mon v.val p) = den (free T b) p := by
    unfold missing live den free
    rw [prod_filter, prod_filter, ← prod_coe_sort T]
    apply prod_congr rfl
    intro v _
    simp [v.property]
  rw [eq]

theorem priorCancel (v : I → ℕ) (p : I → ℝ) (hp : Good p) :
    prior (clip N v) p * (mon (shift (N := N) v) p * missing (live (clip N v)) p) =
      stop p * mon v p := by
  have hm : 0 < missing (live (clip N v)) p := prod_pos (fun i _ => sub_pos.mpr (hp i).2)
  have he : mon (lift (clip N v)) p * mon (shift (N := N) v) p = mon v p := by
    unfold mon
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← pow_add]
    exact congrArg (fun n : ℕ => p i ^ n) (Nat.add_sub_of_le (min_le_left (v i) N))
  rw [prior, splitCylinder, ← he]
  field_simp

def sliced (a : (I → ℕ) → L) (g : L → ℝ) (c : I → Fin (N+1)) (p : I → ℝ) :=
  ∑' v, (if clip N v = c then g (a v) else 0) * law p v

def chunk (u : I → ℕ) (T : Finset (I → ℕ)) (b : T → Fin (N+1)) (p : I → ℝ) :=
  stop p * mon (base u T b) p * (den (free T b) p)⁻¹

theorem groupSum (N : ℕ) (u : I → ℕ) (T : Finset (I → ℕ)) (hn : ∀ v ∈ T, v ≠ 0)
    (p : I → ℝ) (hp : Good p) (G : (I → Fin (N+1)) → ℝ) :
    HasSum (fun r => G (clip N (expand u T r)) * law p (expand u T r))
      (∑ b : T → Fin (N+1), G (clip N (base u T b)) * chunk u T b p) := by
  let x : T → ℝ := fun v => mon v.val p
  have hx : Good x := fun v => monGood p hp _ (hn _ v.property)
  have h := (project N x hx (fun b => G (clip N (base u T b)))).mul_left
    (stop p * mon u p)
  rw [mul_sum] at h
  have eq (b : T → Fin (N+1)) :
      stop p * mon u p * (G (clip N (base u T b)) * cylinder b x) =
        G (clip N (base u T b)) * chunk u T b p := by
    unfold x chunk base
    rw [splitPeriods, factor]
    ring
  simp_rw [eq] at h
  apply h.congr_fun
  intro r
  rw [compact N u T r, law, factor]
  unfold base x
  ring

theorem sliceEq (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ h v, v ∈ T h → v ≠ 0) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (g : L → ℝ) (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) :
    sliced a g c p = ∑ h, ∑ b : T h → Fin (N+1),
      (if clip N (base (u h) (T h) b) = c then g (j h) else 0) *
        chunk (u h) (T h) b p := by
  let E := Equiv.ofBijective _ hb
  let f := fun y => (if clip N (E y) = c then g (a (E y)) else 0) * law p (E y)
  have hs (h : H) : HasSum (fun r => f ⟨h,r⟩) (∑ b : T h → Fin (N+1),
      (if clip N (base (u h) (T h) b) = c then g (j h) else 0) *
        chunk (u h) (T h) b p) := by
    apply (groupSum N (u h) (T h) (hn h) p hp (fun z => if z = c then g (j h) else 0)).congr_fun
    intro r
    change (if clip N (expand (u h) (T h) r) = c then
      g (a (expand (u h) (T h) r)) else 0) * law p (expand (u h) (T h) r) = _
    rw [hj]
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_sigma_of_nonneg (fun y => norm_nonneg (f y))).2
    exact ⟨fun h => (hs h).summable.norm, (hasSum_fintype _).summable⟩
  unfold sliced
  rw [← E.tsum_eq (fun v => (if clip N v = c then g (a v) else 0) * law p v)]
  change ∑' y, f y = _
  rw [hf.tsum_sigma, tsum_fintype]
  exact sum_congr rfl (fun h _ => (hs h).tsum_eq)

def taskWeight (S : Finset (I → ℕ)) (u : I → ℕ) (T : Finset (I → ℕ))
    (b : T → Fin (N+1)) (c : I → Fin (N+1)) (p : I → ℝ) :=
  if clip N (base u T b) = c then
    mon (shift (N := N) (base u T b)) p * (missing (live c) p * den (S \ free T b) p)
  else 0

theorem taskEq (S : Finset (I → ℕ)) (u : I → ℕ) (T : Finset (I → ℕ))
    (hn : ∀ v ∈ S, v ≠ 0) (hs : T ⊆ S)
    (b : T → Fin (N+1)) (c : I → Fin (N+1)) (p : I → ℝ) (hp : Good p) (g : ℝ) :
    prior c p * (g * taskWeight S u T b c p) =
      ((if clip N (base u T b) = c then g else 0) * chunk u T b p) * den S p := by
  have sub : free T b ⊆ S := (filter_subset _ T).trans hs
  have h := denPos (free T b) (fun v hv => hn v (sub hv)) p hp
  have d : den S p = den (S \ free T b) p * den (free T b) p :=
    (prod_sdiff sub).symm
  unfold taskWeight
  split_ifs with he
  · subst c
    rw [chunk, ← priorCancel (N := N) _ p hp, d]
    field_simp
  · ring

end CountSlices
