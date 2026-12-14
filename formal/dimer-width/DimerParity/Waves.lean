import DimerParity.Modes

/-!
The path wave z^j + z^(-j) has zero endpoints when z^(w+1) = 1.
Duplicating it on the two colours adds one to its adjacency eigenvalue.
-/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2] {w : ℕ} [NeZero w]

def wave (z : K) (j : ℕ) := z^j + (z⁻¹)^j
def freq (z : K) := 1 + (z + z⁻¹)

def profile (w : ℕ) (f : ℕ → K) : Site w → K := fun x => f (x.1.val+1)

omit [CharP K 2] in
theorem gap_act (i : Fin w) (b : Bool) (f : ℕ → K) (hf : f 0 = 0) (hw : f (w+1) = 0)
    (g : Gap w) :
    (if 0 < g.1.val ∧ g.1.val < w then
        (link (.inl g : Edge w)).act (profile w f) (i,b) else 0) =
      (if g = (i.castSucc,!b) then f i.val else 0) +
      (if g = (i.succ,b) then f (i.val+2) else 0) := by
  rcases g with ⟨j,c⟩
  change (if 0 < j.val ∧ j.val < w then _ else _) = _
  by_cases hj : 0 < j.val ∧ j.val < w
  · simp only [link, dif_pos hj, if_pos hj, Wire.act, profile, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, Nat.sub_add_cancel hj.1]
    cases b <;> cases c <;> simp <;> split_ifs <;> first | rfl | congr 1 <;> omega
  rw [if_neg hj]
  split_ifs with h1 h2 h3
  · have := congrArg (fun g : Gap w => g.1.val) h1
    have eq := congrArg (fun g : Gap w => g.1.val) h2
    simp at this eq; omega
  · have h := congrArg (fun g : Gap w => g.1.val) h1
    simp at h
    rw [show i.val = 0 by omega, hf, add_zero]
  · have h := congrArg (fun g : Gap w => g.1.val) h3
    simp at h
    rw [show i.val+2 = w+1 by omega, hw, add_zero]
  · simp

omit [CharP K 2] in
theorem adj_profile (i : Fin w) (b : Bool) (f : ℕ → K) (hf : f 0 = 0) (hw : f (w+1) = 0) :
    adj (profile w f) (i,b) = f i.val + f (i.val+2) + f (i.val+1) := by
  have hc (j : Fin w) : (link (.inr j : Edge w)).act (profile w f) (i,b) =
      if j = i then f (i.val+1) else 0 := by
    by_cases h : j = i <;> cases b <;> simp [h, link, Wire.act, profile, Ne.symm]
  rw [adj, Finset.sum_apply, edges, sum_disjSum, sum_filter]
  simp_rw [gap_act i b f hf hw, hc, sum_add_distrib]
  simp

omit [CharP K 2] in
theorem wave_step {z : K} (hz : z ≠ 0) (i : ℕ) :
    wave z i + wave z (i+2) + wave z (i+1) = freq z * wave z (i+1) := by
  simp only [wave, freq, pow_succ]
  field_simp
  ring

theorem mode_freq {z : K} (hz : z ≠ 0) (hn : z ≠ 1) (hw : z^(w+1) = 1) :
    mode w (freq z) := by
  refine ⟨profile w (wave z), fun _ => rfl, ?_, ?_⟩
  · intro h
    have e := congrFun h (0,false)
    have eq : z + z⁻¹ = 0 := by simpa [profile, wave] using e
    have hh := CharTwo.add_eq_zero.mp eq
    have zz : z^2 = 1 := by calc
      _ = z * z⁻¹ := by rw [sq, ← hh]
      _ = 1 := mul_inv_cancel₀ hz
    exact hn ((frobenius_inj K 2) (by simpa [frobenius_def] using zz))
  · funext ⟨i,b⟩
    rw [adj_profile i b _ (by simp [wave, CharTwo.add_self_eq_zero])
      (by simp [wave, inv_pow, hw, CharTwo.add_self_eq_zero])]
    exact wave_step hz i.val

end DimerStrip.Parity
