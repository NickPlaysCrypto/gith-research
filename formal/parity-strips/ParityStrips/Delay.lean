import ParityStrips.Main

/-! Full rank at a single strictly positive shift certifies every tail
when the realization has exactly that dimension. -/
open Module
noncomputable section
namespace ParityStrips

variable {w : ℕ}

def observe (T : Op (Fin w) ℝ) (l : ℕ) :
    State (Fin w) ℝ →ₗ[ℝ] (Fin (2^w) → ℝ) where
  toFun v i := (T^(l+i.val)) v ∅
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def samples (T : Op (Fin w) ℝ) (j : Fin (2^w)) := (T^j.val) empty

theorem shifted (T : Op (Fin w) ℝ) (l : ℕ) :
    observe T l ∘ samples T =
      (fun j i : Fin (2^w) => (T^(l+i.val+j.val)) empty ∅) := by
  funext j i
  simp [observe,samples,pow_add,Module.End.mul_apply]

theorem observe_add (T : Op (Fin w) ℝ) (l n : ℕ) (v : State (Fin w) ℝ) :
    observe T (l+n) v = observe T l ((T^n) v) := by
  funext i
  change (T^(l+n+i.val)) v ∅ = (T^(l+i.val)) ((T^n) v) ∅
  rw [Nat.add_right_comm,pow_add,Module.End.mul_apply]

theorem certified (T : Op (Fin w) ℝ) (l : ℕ)
    (hi : LinearIndependent ℝ (fun j i : Fin (2^w) => (T^(l+1+i.val+j.val)) empty ∅)) :
    ExactOrder (fun n => (T^n) empty ∅) (2^w) := by
  rw [← shifted] at hi
  have hs := LinearIndependent.of_comp (observe T (l+1)) hi
  let : Nonempty (Fin (2^w)) := ⟨⟨0,by positivity⟩⟩
  have inj : Function.Injective (observe T (l+1)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [State,Fintype.card_finset])).mpr
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hi.span_eq_top_of_card_eq_finrank (by simp)]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨samples T j,rfl⟩
  have it : Function.Injective T := by
    intro x y h
    apply inj
    rw [observe_add, observe_add T l 1 y, pow_one,h]
  have io (n : ℕ) : Function.Injective (observe T (l+1+n)) := by
    intro x y h
    rw [observe_add, observe_add T (l+1) n y] at h
    have he := inj h
    rw [Module.End.pow_apply, Module.End.pow_apply] at he
    exact it.iterate n he
  have lower (r N : ℕ) (c : ℕ → ℝ) (hc : Recurs (fun n => (T^n) empty ∅) r N c) : 2^w ≤ r := by
    apply order_from_block _ hc (Nat.le_add_left N (l+1))
    rw [← shifted]
    exact hs.map' _ (LinearMap.ker_eq_bot.mpr (io N))
  obtain ⟨r,hr,c,hc⟩ := universal_upper T
  exact ⟨⟨c,le_antisymm hr (lower _ _ _ hc) ▸ hc⟩,lower⟩

end ParityStrips
