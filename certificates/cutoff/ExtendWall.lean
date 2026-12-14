import Inclusive270
namespace GroupCutoff.Strategy.Beyond
open Sweep

theorem localOfWall {b D a d h : ℕ} (w : Wall b D a)
    (cert : a ≤ d ∧ h+1 < d+b ∧ h+D+1 < 2*d+b) :
    Profile.Bad d h (.one (d+b)) := by
  intro f
  exact w d cert.1 h cert.2.1 cert.2.2 (Profile.plain.mp f)

/-- One virtual path fixes the entire column, first by padding, then by disclosure. -/
theorem pathWall {b D s : ℕ} (ks : List ℕ)
    (ok : 1 < s ∧ 0 < b ∧ s ≤ D ∧ D+2 ≤ 2*s+b ∧
      pathTest s (s+b) (2*s+b-D-2) ks = true) : Wall b D s := by
  obtain ⟨hs,hb,hD,hb',path⟩ := ok
  have core : ∀ d, s ≤ d → d ≤ D → Point b D d := by
    intro d lo hi k _ lt f
    apply path_sound path hs (by omega) (s+b) (d-s) le_rfl
    constructor
    · rw [Nat.add_sub_of_le lo,show s+b+(d-s) = d+b by omega]
      obtain ⟨n,U,t,c,h,a⟩ := f
      exact ⟨n,U,t,c,by omega,a⟩
    · omega
  intro d le
  induction d, le using Nat.le_induction with
  | base => exact core _ le_rfl hD
  | succ d le ih =>
    by_cases hd : D ≤ d
    · exact beyond hb (by omega) hd ih
    · exact core _ (by omega) (by omega)

end GroupCutoff.Strategy.Beyond
