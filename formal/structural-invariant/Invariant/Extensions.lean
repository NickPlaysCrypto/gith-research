import Mathlib

namespace Invariant

theorem H1_fixed {S : Type*} (T : S → S) (μ : S → ℕ) (P : S → Prop)
    (dec : ∀ s, T s ≠ s → μ (T s) < μ s) (back : ∀ s, P (T s) → P s) (s : S) :
    ∃ n ≤ μ s, T (T^[n] s) = T^[n] s ∧ (P (T^[n] s) → P s) := by
  by_cases h : T s = s
  · exact ⟨0,Nat.zero_le _,h,id⟩
  · have lt := dec s h
    obtain ⟨n,hn,hfix,hp⟩ := H1_fixed T μ P dec back (T s)
    exact ⟨n+1,by omega,by simpa [Function.iterate_succ_apply] using hfix,
      by simpa [Function.iterate_succ_apply] using (back s) ∘ hp⟩
termination_by μ s

def koopman {S : Type*} (T : S → S) : (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun f := f ∘ T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem H2_conserved {S : Type*} (T : S → S) (I : S → ℚ) (h : ∀ s, I (T s) = I s) :
    koopman T I = I := funext h

/-- The coefficient identities witness closure of the selected observable family. -/
theorem H2_coefficients {S I : Type*} [Fintype I] (T : S → S) (obs : I → S → ℚ)
    (A : Matrix I I ℚ) (closure : ∀ i s, obs i (T s) = ∑ j, A i j * obs j s) (c : I → ℚ) :
    koopman T (fun s => ∑ i, c i * obs i s) =
      fun s => ∑ j, (∑ i, c i * A i j) * obs j s := by
  ext s
  change (∑ i, c i * obs i (T s)) = _
  simp only [closure, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem H3_localize {S : Type*} (K : Set S) (r : S → K) (P : S → Prop)
    (h : ∀ s, P s ↔ P (r s)) :
    ((∀ s, P s) ↔ ∀ k : K, P k) ∧ ((∃ s, P s) ↔ ∃ k : K, P k) :=
  ⟨⟨fun all k => all k, fun all s => (h s).2 (all (r s))⟩,
   ⟨fun ⟨s,hs⟩ => ⟨r s,(h s).1 hs⟩, fun ⟨k,hk⟩ => ⟨k,hk⟩⟩⟩

end Invariant
