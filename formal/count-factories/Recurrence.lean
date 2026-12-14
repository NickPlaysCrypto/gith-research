import Memory

/-! One-variable reverse arithmetic. A polynomial-coefficient recurrence
on a binary sequence of bounded order becomes deterministic on a finite
window. This argument uses only the finiteness of polynomial root sets. -/
noncomputable section
namespace CountRecurrence
open Finset Polynomial
open scoped Classical Polynomial

def ind (s : Set ℕ) (n : ℕ) : ℝ := if n ∈ s then 1 else 0

def Recurs (s : Set ℕ) : Prop :=
  ∃ (D K : ℕ) (q : ℝ[X]) (p : Fin D → ℝ[X]), q ≠ 0 ∧
    ∀ n ≥ K, q.eval (n:ℝ) * ind s (n+D) = ∑ i, (p i).eval (n:ℝ) * ind s (n+i.val)

theorem avoid {L : Type} [Finite L] (P : L → ℝ[X]) :
    ∃ K : ℕ, ∀ l n, K ≤ n → (P l).eval (n:ℝ) = 0 → P l = 0 := by
  let roots := fun l => {n : ℕ | (P l).IsRoot (n:ℝ)}
  have h : (⋃ l ∈ {l | P l ≠ 0}, roots l).Finite := by
    refine (Set.toFinite _).biUnion ?_
    intro l hl
    exact (Polynomial.finite_setOfPred_isRoot hl).preimage
      (Nat.cast_injective (R := ℝ)).injOn
  obtain ⟨k,hk⟩ := h.bddAbove
  refine ⟨k+1, ?_⟩
  intro l n hn he
  by_contra hp
  have le : n ≤ k := hk (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨hp,he⟩⟩)
  omega

def window (D : ℕ) (s : Set ℕ) (n : ℕ) (i : Fin D) : Bool :=
  decide (n+i.val ∈ s)

theorem periodic {s : Set ℕ} (h : Recurs s) : IsSemilinearSet s := by
  obtain ⟨D,K,q,p,hq,hrec⟩ := h
  let val := fun b : Bool => if b then (1:ℝ) else 0
  let rel := fun z : (Fin D → Bool) × Bool =>
    q * C (val z.2) - ∑ i, p i * C (val (z.1 i))
  obtain ⟨B,hB⟩ := avoid rel
  have step (n : ℕ) (hn : K+B ≤ n) :
      q * C (ind s (n+D)) = ∑ i, p i * C (ind s (n+i.val)) := by
    have hr := hB (window D s n, decide (n+D ∈ s)) n (by omega) (by
      simpa [rel, val, window, ind, eval_finsetSum, apply_ite (Polynomial.eval (n:ℝ))] using sub_eq_zero.mpr (hrec n (by omega)))
    simpa [rel,val,window,ind,sub_eq_zero] using hr
  have next (n m : ℕ) (hn : K+B ≤ n) (hm : K+B ≤ m)
      (e : window D s n = window D s m) : n+D ∈ s ↔ m+D ∈ s := by
    have he (i : Fin D) : ind s (n+i.val) = ind s (m+i.val) := by
      have ee : n+i.val ∈ s ↔ m+i.val ∈ s := by simpa [window] using congrFun e i
      simp [ind,ee]
    have heq := step n hn
    simp_rw [he, ← step m hm] at heq
    have z := C_injective (mul_left_cancel₀ hq heq)
    unfold ind at z
    split_ifs at z <;> simp_all only [one_ne_zero, zero_ne_one, iff_self]
  obtain ⟨x,y,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => window D s (K+B+n))
  obtain ⟨a,b,ha,hb,hab,hwin⟩ : ∃ a b : ℕ, K+B ≤ a ∧ K+B ≤ b ∧ a < b ∧
      window D s a = window D s b := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨K+B+x,K+B+y,by omega,by omega,by omega,e⟩
    · exact ⟨K+B+y,K+B+x,by omega,by omega,by omega,e.symm⟩
  have walk (r : ℕ) : window D s (a+r) = window D s (b+r) := by
    induction r with
    | zero => exact hwin
    | succ r ih =>
      funext i
      have he : a+(r+1)+i.val ∈ s ↔ b+(r+1)+i.val ∈ s := by
        by_cases h : i.val+1 < D
        · have hz : a+r+(i.val+1) ∈ s ↔ b+r+(i.val+1) ∈ s := by
            simpa [window] using congrFun ih ⟨i.val+1,h⟩
          rwa [show a+(r+1)+i.val = a+r+(i.val+1) by omega,
            show b+(r+1)+i.val = b+r+(i.val+1) by omega]
        · rw [show a+(r+1)+i.val = a+r+D by omega, show b+(r+1)+i.val = b+r+D by omega]
          exact next _ _ (by omega) (by omega) ih
      simp [window,he]
  rw [Nat.isSemilinearSet_iff_ultimately_periodic]
  refine ⟨a+D,b-a,by omega,?_⟩
  intro n hn
  let r := n - (a+D)
  have hh := next _ _ (by omega) (by omega) (walk r)
  rwa [show a+r+D = n by unfold r; omega,show b+r+D = n+(b-a) by unfold r; omega] at hh

theorem iffRecurs (s : Set ℕ) : Recurs s ↔ IsSemilinearSet s := by
  refine ⟨periodic,?_⟩
  rw [Nat.isSemilinearSet_iff_ultimately_periodic]
  rintro ⟨K,D,hD,h⟩
  let z : Fin D := ⟨0,hD⟩
  refine ⟨D,K,1,fun i => if i = z then 1 else 0,one_ne_zero,?_⟩
  intro n hn
  rw [sum_eq_single z]
  · simp [z,ind,h n hn]
  · intro i _ hi; simp [hi]
  · simp

theorem noSquares : ¬ Recurs (Set.range (fun n : ℕ => n^2)) := by
  intro h
  obtain ⟨K,D,hD,hp⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp (periodic h)
  let n := K+D
  have hn : K ≤ n^2 := by unfold n; nlinarith
  obtain ⟨m,hm⟩ := (hp (n^2) hn).1 ⟨n,rfl⟩
  have lt : n < m := by by_contra! hle; nlinarith
  have hge : n+1 ≤ m := lt
  have : D ≤ n := by unfold n; omega
  nlinarith

end CountRecurrence
