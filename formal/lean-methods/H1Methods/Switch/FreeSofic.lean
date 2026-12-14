import H1Methods.Switch.Fragment
import Mathlib.Logic.Equiv.Fintype

/-!
# Finite permutation models of free groups

Every finite set is separated by a single homomorphism to a finite permutation
group. The left regular action of that finite group makes distinct marked
elements disagree everywhere. The alphabet need not be finite.
-/

namespace Switch.FreeSofic
open Equiv Switch.Amplify Switch.Fragment
variable {X : Type}

def LocalAction (T : Finset (FreeGroup X)) (ρ : FreeGroup X →* Perm T) : Prop :=
  ∀ x (v : T), FreeGroup.of x * v.val ∈ T →
    (ρ (FreeGroup.of x) v).val = FreeGroup.of x * v.val

/-- The partial left action of one generator on the vertices of T is injective. -/
theorem extend_generator (T : Finset (FreeGroup X)) (x : X) :
    ∃ σ : Perm T, ∀ v : T, FreeGroup.of x * v.val ∈ T →
      (σ v).val = FreeGroup.of x * v.val := by
  classical
  let D := {v : T // FreeGroup.of x * v.val ∈ T}
  let g : D → T := fun v => ⟨FreeGroup.of x * v.val.val, v.property⟩
  have hg : Function.Injective g := by
    intro u v h
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (fun v : D => v.val) g
    Subtype.val_injective hg
  exact ⟨σ, fun v hv => congrArg Subtype.val (hσ ⟨v, hv⟩)⟩

theorem local_action (T : Finset (FreeGroup X)) :
    ∃ ρ : FreeGroup X →* Perm T, LocalAction T ρ := by
  choose σ hσ using extend_generator T
  refine ⟨FreeGroup.lift σ, ?_⟩
  intro x v hv
  rw [FreeGroup.lift_apply_of]
  exact hσ x v hv

/-- A finite set of vertices suffices for the path from u to g*u. Its
validity persists in every larger finite set, for any local extension. -/
theorem finite_path (g u : FreeGroup X) :
    ∃ B : Finset (FreeGroup X), ∀ T : Finset (FreeGroup X), B ⊆ T →
      ∀ ρ : FreeGroup X →* Perm T, LocalAction T ρ →
        ∀ v : T, v.val = u → (ρ g v).val = g * u := by
  classical
  induction g using FreeGroup.induction_on generalizing u with
  | C1 =>
    refine ⟨∅, ?_⟩
    intro T _ ρ _ v hv
    simp [hv]
  | of x =>
    refine ⟨{FreeGroup.of x * u}, ?_⟩
    intro T hT ρ hρ v hv
    subst u
    exact hρ x v (hT (Finset.mem_singleton_self _))
  | inv_of x _ =>
    refine ⟨{(FreeGroup.of x)⁻¹ * u}, ?_⟩
    intro T hT ρ hρ v hv
    let w : T := ⟨(FreeGroup.of x)⁻¹ * u, hT (Finset.mem_singleton_self _)⟩
    have hw : FreeGroup.of x * w.val = v.val := by simp [w, hv]
    have he : ρ (FreeGroup.of x) w = v := by
      apply Subtype.ext
      exact (hρ x w (hw.symm ▸ v.property)).trans hw
    rw [map_inv, Perm.inv_eq_iff_eq.mpr he.symm]
  | mul g h ihg ihh =>
    obtain ⟨B, hb⟩ := ihg (h * u)
    obtain ⟨C, hc⟩ := ihh u
    refine ⟨B ∪ C, ?_⟩
    intro T hT ρ hρ v hv
    rw [map_mul, Perm.mul_apply, mul_assoc]
    exact hb T (Finset.subset_union_left.trans hT) ρ hρ _
      (hc T (Finset.subset_union_right.trans hT) ρ hρ v hv)

/-- A finite permutation representation injective on the entire prescribed fragment. -/
theorem separate (S : Finset (FreeGroup X)) :
    ∃ (T : Finset (FreeGroup X)) (ρ : FreeGroup X →* Perm T),
      Set.InjOn ρ (↑S : Set (FreeGroup X)) := by
  classical
  choose B hB using fun g : FreeGroup X => finite_path g 1
  let T := insert (1 : FreeGroup X) (S.biUnion B)
  let v : T := ⟨1, Finset.mem_insert_self _ _⟩
  obtain ⟨ρ, hρ⟩ := local_action T
  have hv (g : FreeGroup X) (hg : g ∈ S) : (ρ g v).val = g := by
    have hsub : B g ⊆ T :=
      fun _ hw => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, hw⟩)
    exact (hB g T hsub ρ hρ v rfl).trans (mul_one g)
  refine ⟨T, ρ, ?_⟩
  intro g hg h hh eq
  exact (hv g hg).symm.trans ((congrArg (fun σ : Perm T => (σ v).val) eq).trans (hv h hh))

theorem regular_hamming {K : Type} [Group K] [Fintype K] [DecidableEq K]
    {g h : K} (hne : g ≠ h) :
    hamming (MulAction.toPermHom K K g) (MulAction.toPermHom K K h) = 1 := by
  have hz : IsEmpty {v : K // MulAction.toPermHom K K g v = MulAction.toPermHom K K h v} :=
    ⟨fun v => hne (mul_right_cancel (show g * v.val = h * v.val from v.property))⟩
  unfold hamming
  rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div, sub_zero]

theorem exact_model (S : Finset (FreeGroup X)) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A)
      (p : FreeGroup X →* Perm A),
      ∀ g ∈ S, ∀ h ∈ S, g ≠ h → hamming (p g) (p h) = 1 := by
  classical
  obtain ⟨T, ρ, hρ⟩ := separate S
  let K := Perm T
  have : Finite K := Finite.of_injective (fun σ : K => (σ : T → T))
    (fun _ _ h => Equiv.ext (congrFun h))
  let : Fintype K := Fintype.ofFinite K
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    (MulAction.toPermHom K K).comp ρ, ?_⟩
  intro g hg h hh hne
  exact regular_hamming (show ρ g ≠ ρ h from fun he => hne (hρ hg hh he))

/-- Free groups on arbitrary alphabets have exact sofic models. -/
theorem free_sofic (X : Type) : Sofic (FreeGroup X) := by
  intro S hS η hη
  obtain ⟨A, fA, nA, dA, p, h⟩ := exact_model S
  refine ⟨A, fA, nA, dA, p, map_one p, ?_, ?_⟩
  · intro g _ k _ _
    rw [map_mul, hamming_self]
    exact hη
  · intro g hg hne
    rw [move, ← map_one p, h g hg 1 hS hne, sub_self]
    exact hη

end Switch.FreeSofic
