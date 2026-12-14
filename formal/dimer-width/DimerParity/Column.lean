import DimerParity.Gates

/-!
Index every column edge by the corresponding filling bit in DimerStrip.
The legal masks give precisely the complemented action of all edge gates.
The last two identities describe how boundary operators cross one column.
-/
open Finset
open scoped Classical
noncomputable section
namespace DimerStrip.Parity
abbrev Site (w : ℕ) := Fin w × Bool
abbrev Gap (w : ℕ) := Fin (w+1) × Bool
abbrev Edge (w : ℕ) := Gap w ⊕ Fin w
variable {w : ℕ} {K : Type} [Field K]

def edges (w : ℕ) : Finset (Edge w) :=
  (univ.filter (fun g : Gap w => 0 < g.1.val ∧ g.1.val < w)).disjSum univ

def link [NeZero w] : Edge w → Wire (Site w)
  | .inl (j,b) => if h : 0 < j.val ∧ j.val < w then
      ⟨(⟨j.val-1, by omega⟩, b), (⟨j.val,h.2⟩,!b)⟩
    else ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne w)⟩,b), (⟨0, Nat.pos_of_ne_zero (NeZero.ne w)⟩,b)⟩
  | .inr j => ⟨(j,true),(j,false)⟩

variable [NeZero w]
def col (w : ℕ) (K : Type) [NeZero w] [Field K] : Op (Site w) K := J * fill link (edges w)
def adj (u : Site w → K) : Site w → K := ∑ e ∈ edges w, (link e).act u

theorem gap_hit (i : Fin w) (b : Bool) (g : Gap w)
    (h : 0 < g.1.val ∧ g.1.val < w) :
    (link (Sum.inl g : Edge w)).hit (i,b) =
      (if g = (i.castSucc,!b) then (1 : ℤ) else 0) +
      (if g = (i.succ,b) then 1 else 0) := by
  rcases g with ⟨j,c⟩
  change 0 < j.val ∧ j.val < w at h
  simp only [Wire.hit, δ, Pi.add_apply, link, dif_pos h, Prod.mk.injEq, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  cases b <;> cases c <;> simp <;> split_ifs <;> omega

theorem bridge_hit (i : Fin w) (b : Bool) (j : Fin w) :
    (link (Sum.inr j : Edge w)).hit (i,b) = if j = i then 1 else 0 := by
  cases b <;> simp [Wire.hit, δ, link, eq_comm]

omit [NeZero w] in
theorem good (f : Filling w) :
    f.1.disjSum f.2 ⊆ edges w ↔ (∀ b, bit f.1 0 b = 0) ∧ (∀ b, bit f.1 w b = 0) := by
  rw [edges, disjSum_subset]
  simp only [ toLeft_disjSum, toRight_disjSum,
    subset_iff, mem_filter, mem_univ, true_and, bit, show 0 < w+1 by omega, dif_pos,
    Nat.lt_succ_self]
  constructor
  · rintro ⟨h,_⟩
    constructor <;> intro b <;> split
    · rename_i hm; exact False.elim ((Nat.lt_irrefl 0) (h hm).1)
    · rfl
    · rename_i hm; exact False.elim ((Nat.lt_irrefl w) (h hm).2)
    · rfl
  rintro ⟨h,k⟩
  refine ⟨?_, by simp⟩
  rintro ⟨j,b⟩ hj
  specialize h b; specialize k b
  have h0 : j.val ≠ 0 := by
    intro eq
    have ej : j = ⟨0, by omega⟩ := Fin.ext eq
    rw [ej] at hj; exact one_ne_zero ((if_pos hj).symm.trans h)
  have hw : j.val ≠ w := by
    intro eq
    have ej : j = ⟨w, by omega⟩ := Fin.ext eq
    rw [ej] at hj; exact one_ne_zero ((if_pos hj).symm.trans k)
  change 0 < j.val ∧ j.val < w
  omega

theorem legal_occ (A B : Mask w) (f : Filling w) (h : f.1.disjSum f.2 ⊆ edges w) :
    Legal A B f ↔ occ B + (∑ e ∈ f.1.disjSum f.2, (link e).hit) = occ Aᶜ := by
  have hh := (good f).mp h
  have calc_hit (i : Fin w) (b : Bool) :
      (∑ e ∈ f.1.disjSum f.2, (link e).hit) (i,b) =
      bit f.1 i.val (!b) + bit f.1 (i.val+1) b + vac f.2 i.val := by
    rw [Finset.sum_apply, sum_disjSum]
    have ee : (∑ g ∈ f.1, (link (Sum.inl g : Edge w)).hit (i,b)) =
        ∑ g ∈ f.1, ((if g = (i.castSucc,!b) then (1 : ℤ) else 0) +
          (if g = (i.succ,b) then 1 else 0)) := by
      apply sum_congr rfl
      intro g hg
      apply gap_hit
      have := h (mem_disjSum.mpr (Or.inl ⟨g,hg,rfl⟩))
      simpa [edges] using this
    rw [ee, sum_add_distrib]
    simp [sum_ite_eq', bridge_hit, bit, vac, i.isLt, show i.val < w+1 by omega,
      show i.val+1 < w+1 by omega, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have expr (i : Fin w) (b : Bool) : occ Aᶜ (i,b) = 1 - bit A i.val b := by
    by_cases h : (i,b) ∈ A <;> simp [occ, bit, h]
  have exprB (i : Fin w) (b : Bool) : occ B (i,b) = bit B i.val b := by simp [occ, bit]
  simp only [Legal, hh.1, hh.2, forall_const, true_and, funext_iff, Prod.forall, Pi.add_apply, expr, exprB, calc_hit]
  constructor
  · intro he i b; have := he i i.isLt b; omega
  · intro he j hj b; have := he ⟨j,hj⟩ b; dsimp at this; omega

theorem col_apply (v : State (Site w) K) (A : Mask w) :
    col w K v A = ∑ B : Mask w, ∑ f : Filling w, if Legal A B f then v B else 0 := by
  change fill link (edges w) v Aᶜ = _
  simp only [fill, LinearMap.sum_apply, Finset.sum_apply]
  change (∑ t ∈ (edges w).powerset, ∑ B : Mask w,
      if occ B + (∑ e ∈ t, (link e).hit) = occ Aᶜ then v B else 0) = _
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  have eq : (edges w).powerset = univ.filter (fun t => t ⊆ edges w) := by ext; simp
  rw [eq, sum_filter]
  symm
  refine Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm _ _ ?_
  intro f
  change (if Legal A B f then v B else 0) =
    if f.1.disjSum f.2 ⊆ edges w then (if occ B + (∑ e ∈ f.1.disjSum f.2, (link e).hit) =
      occ Aᶜ then v B else 0) else 0
  by_cases hs : f.1.disjSum f.2 ⊆ edges w
  · simp only [if_pos hs, legal_occ A B f hs]
  have hn : ¬ Legal A B f := fun hl => hs ((good f).mpr ⟨hl.1, hl.2.1⟩)
  simp [hn, hs]

variable [CharP K 2]

theorem col_injective : Function.Injective (col w K) := by
  have hi : Function.Injective (J : Op (Site w) K) := by
    intro x y h
    have eq := congrArg (J : Op (Site w) K) h
    simpa only [← Module.End.mul_apply, JJ, Module.End.one_apply] using eq
  exact hi.comp (fill_properties link (edges w) (0 : Site w → K)).1

theorem col_create (u : Site w → K) : col w K * create u = lower u * col w K := by
  rw [col, mul_assoc, ← (fill_properties link (edges w) u).2.1, ← mul_assoc, Jcreate, mul_assoc]

theorem col_lower (u : Site w → K) :
    create u * col w K = col w K * (lower u + create (adj u)) := by
  rw [col, ← mul_assoc, ← Jlower, mul_assoc, (fill_properties link (edges w) u).2.2, mul_assoc, adj]

end DimerStrip.Parity
