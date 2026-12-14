import Script
open Finset
namespace GroupCutoff.Strategy.Profile

def pool (a p : ℕ) := node (one a) (one p)

theorem widen {d h a p b q : ℕ}
    (bad : Bad d h (pool a p)) (m : a+p ≤ b+q) (n : p ≤ q) :
    Bad d h (pool b q) := by
  rintro ⟨N,U,ps,e,f⟩
  cases ps with
  | nil => simp [tab,pool] at e
  | cons Q qs =>
    cases qs with
    | cons => simp [tab,pool] at e
    | nil =>
      simp only [tab,pool,node.injEq,one.injEq] at e
      have total := card_sdiff_add_card_inter U Q
      obtain ⟨P,hp,ep⟩ := exists_subset_card_eq (s := U ∩ Q) (show p ≤ (U ∩ Q).card by omega)
      obtain ⟨V,pv,vu,ev⟩ := exists_subsuperset_card_eq (hp.trans inter_subset_left)
        (show P.card ≤ a+p by omega) (by omega)
      obtain ⟨s,k,ok⟩ := f
      refine bad ⟨N,V,[P],?_,s,k,?_⟩
      · simp [tab,pool,card_sdiff_of_subset pv,inter_eq_right.mpr pv,ep,ev]
      · intro A x
        obtain ⟨au,c,t⟩ := (family_iff ..).mp x
        apply ok A; apply (family_iff U A d [Q]).mpr
        exact ⟨au.trans vu,c,by
          simp only [List.forall_mem_singleton] at t ⊢
          exact fun r => t (disjoint_of_subset_right (hp.trans inter_subset_right) r)⟩

theorem extend_pool {d h a p : ℕ} (bad : Bad d h (pool a p)) (ha : 0 < a)
    (k : ℕ) : Bad (d+k) (h+k) (pool (a+k) p) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    apply disclose 0
    · simp [pool,atMask]
    · have f : 1 < a + k.succ := by omega
      simpa [pool,charge,atMask,project,removeFirst,f] using ih

theorem transport {d h a p : ℕ} (bad : Bad d h (pool a p)) (ha : 0 < a)
    {D H b q : ℕ} (req : decide (d ≤ D ∧ p ≤ q ∧ a+(D-d)+p ≤ b+q ∧ H ≤ h+(D-d)) = true) :
    Bad D H (pool b q) := by
  obtain ⟨x,y,z,r⟩ := of_decide_eq_true req
  have t := widen (extend_pool bad ha (D-d)) z y
  rw [Nat.add_sub_of_le x] at t
  exact relax t r
#print axioms transport
end GroupCutoff.Strategy.Profile
