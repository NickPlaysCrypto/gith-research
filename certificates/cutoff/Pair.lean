import Query
open Finset
namespace GroupCutoff.Strategy

theorem fixed_same {d m p h : ℕ} (valid : decide (0 < d ∧ 0 < p) = true)
    (t : ¬ Can (d-1) (m-1) (m-1) (charge h p)) : ¬ Can d m p h := by
  obtain ⟨hd,hp⟩ := of_decide_eq_true valid
  rintro ⟨n,U,P,pu,rfl,rfl,s,hs,correct⟩
  have a : feasible U d h [P,P] :=
    ⟨s,hs,fun A m => correct A (mem_filter.mp m).1⟩
  have e : P ∩ P = P := by simp
  have z := fixed_two a hd pu (by rwa [e])
  rw [e] at z
  exact t z
end GroupCutoff.Strategy
