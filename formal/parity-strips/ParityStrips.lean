import ParityStrips.Global
import ParityStrips.Bilayer
import ParityStrips.Interactions

/-! One nonempty row pattern gives sharp results in two models and an
exponential lower bound in a third. All boundaries are open. -/
noncomputable section
namespace ParityStrips

theorem marked {w : ℕ} {L : Form} {y : K} (hw : 0 < w)
    (hy : IsPrimitiveRoot y (2^w+1)) (g : Good L (freq y) w) :
    ∃ i : Fin w, label L (freq y) i = 1 := by
  by_contra! hn
  let t := freq y
  have he (k : ℕ) (hk : k < w) : diag L t (path L t (k+1)) = 0 :=
    (bits _).resolve_right (hn ⟨k,hk⟩)
  have h (j : ℕ) (hj : j ≤ w+1) : t * path L t j = wave y j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [path,wave,CharTwo.add_self_eq_zero]
    | one => simp [t,path,wave,freq]
    | more k ih ih' =>
      rw [path.eq_3, he k (by omega), map_zero, add_zero,mul_add,
        ih (by omega),← mul_assoc, mul_assoc t, ih' (by omega),add_comm]
      exact wave_step (hy.ne_zero (Nat.succ_ne_zero _)) _
  have hz := h (w+1) le_rfl
  rw [endpoint hw (freq_fixed hy) g,mul_zero] at hz
  have hd := Nat.le_of_dvd (Nat.succ_pos w) ((wave_zero hy _).mp hz.symm)
  have := Nat.lt_two_pow_self (n:=w)
  omega

/-- The same width-dependent row bits work for all lengths and interactions. -/
theorem three_models (w : ℕ) (hw : 0 < w) :
    ∃ b : Fin w → Bit, (∃ i, b i = 1) ∧
      (∀ i, weights b i = 1 ∨ weights b i = 2) ∧
      Pattern (partition (weights b)) (2^w) ∧
      ExactOrder (fun n => ((partition (weights b) n : ℤ) : ℝ)) (2^w) ∧
      (∀ p q : ℕ, Even p → Odd q → ExactOrder (gas b ((p : ℝ)/q)) (2^w)) ∧
      (∃ bad : Finset ℝ, ∀ η ∉ bad, ExactOrder (gas b η) (2^w)) ∧
      (∀ r N c, Recurs (fun n => (bilayer (rungs b) n : ℝ)) r N c → 2^w ≤ r) := by
  obtain ⟨y,hy⟩ := primitive hw
  obtain ⟨L,h1,h2⟩ := form_exists hw hy
  have g : Good L (freq y) w := ⟨h1,h2⟩
  let b := label L (freq y) (w:=w)
  have hb := parity hw hy g
  obtain ⟨ha,hp⟩ := integer_lifts hb _ (weights_spec b).2
  exact ⟨b,marked hw hy g,(weights_spec b).1,ha,hp,fun _ _ => rational_gas hb,
    generic_gas hb,unit_rungs hb⟩

theorem minimum {u : ℕ → ℝ} {d : ℕ} (h : ExactOrder u d) :
    IsLeast {r : ℕ | ∃ (N : ℕ) (c : ℕ → ℝ), ∀ n ≥ N, u (n+r) = ∑ j ∈ Finset.range r, c j * u (n+j)} d := by
  refine ⟨⟨0,h.1⟩,?_⟩
  rintro r ⟨N,c,hc⟩
  exact h.2 r N c hc

/-- A statement using global sums over edge subsets and the full recurrence equation. -/
theorem global_result (w : ℕ) (hw : 0 < w) :
    ∃ b : Fin w → Bit, (∀ i, weights b i = 1 ∨ weights b i = 2) ∧
      (∀ n, ((total (matching (weights b)) n : ℤ) : ZMod 2) = 0 ↔ 2^w+1 ∣ n+1) ∧
      (let Z := fun n => ((total (matching (weights b)) n : ℤ) : ℝ)
       IsLeast {r : ℕ | ∃ (N : ℕ) (c : ℕ → ℝ), ∀ n ≥ N,
         Z (n+r) = ∑ j ∈ Finset.range r, c j * Z (n+j)} (2^w)) ∧
      (∀ p q : ℕ, Even p → Odd q → ExactOrder (total (interaction b ((p : ℝ)/q))) (2^w)) ∧
      (∃ bad : Finset ℝ, ∀ η ∉ bad, ExactOrder (total (interaction b η)) (2^w)) := by
  obtain ⟨b,_,hwts,hp,he,hr,hg,_⟩ := three_models w hw
  refine ⟨b,hwts,?_,?_,?_,?_⟩
  · rw [matching_sum]; exact hp
  · rw [matching_sum]; exact minimum he
  · simpa only [gas_sum] using hr
  · simpa only [gas_sum] using hg

end ParityStrips
