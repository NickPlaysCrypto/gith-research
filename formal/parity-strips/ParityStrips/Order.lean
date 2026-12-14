import ParityStrips.Hankel

/-! A finite-dimensional linear representation gives a recurrence. -/
open Finset Module
open scoped Classical
noncomputable section
namespace ParityStrips

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem recurrence (T : Module.End ℝ V) (v : V) (out : V →ₗ[ℝ] ℝ) :
    ∃ r ≤ finrank ℝ V, ∃ c, Recurs (fun n => out ((T^n) v)) r 0 c := by
  let walk (i : ℕ) := (T^i) v
  let U (r : ℕ) := Submodule.span ℝ (walk '' (↑(range r) : Set ℕ))
  have dep : ∃ r ≤ finrank ℝ V, walk r ∈ U r := by
    by_contra! hn
    have grows (r : ℕ) (hr : r ≤ finrank ℝ V) : U r < U (r+1) := by
      refine lt_iff_le_not_ge.mpr ⟨Submodule.span_mono (Set.image_mono ?_), ?_⟩
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))
      · intro h
        exact hn r hr (h (Submodule.subset_span ⟨r, mem_range.mpr (Nat.lt_succ_self _), rfl⟩))
    have lo (j : ℕ) (hj : j ≤ finrank ℝ V + 1) : j ≤ finrank ℝ (U j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt (grows j (by omega))))
    exact (Nat.not_succ_le_self _) ((lo _ le_rfl).trans (U _).finrank_le)
  obtain ⟨r,hr,hm⟩ := dep
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm
  refine ⟨r,hr,c,?_⟩
  intro n _
  have he := congrArg (fun z => out ((T^n) z)) hc.symm
  simpa [walk,pow_add,Module.End.mul_apply,map_sum] using he

theorem necessary_dimension {z : ℕ → ℤ} {d : ℕ} (hd : 0 < d) (hz : Pattern z d)
    (T : Module.End ℝ V) (v : V) (out : V →ₗ[ℝ] ℝ) (N : ℕ)
    (h : ∀ n, (z (N+n) : ℝ) = out ((T^n) v)) : d ≤ finrank ℝ V := by
  obtain ⟨r,hr,c,hc⟩ := recurrence T v out
  apply le_trans _ hr
  apply obstruction hd hz (N:=N) (c:=c)
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.add_assoc, h]
  exact hc n (Nat.zero_le _)

end ParityStrips
