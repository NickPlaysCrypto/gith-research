import Region
import Path
namespace GroupCutoff.Strategy.Profile
open Cut
theorem splitPair {d n h : ℕ} (cert : decide (1 < d ∧ d < n ∧ 2 ≤ h) = true)
    (a : Bad d (h-1) (one (n-1))) (b : Bad (d-1) (h-2) (one (n-1))) : Bad d h (one n) :=
  fun f => combine_two cert (fun x => a (plain.mpr (pool_full x (by
    have := of_decide_eq_true cert; omega)))) (fun x => b (plain.mpr (pool_full x (by
    have := of_decide_eq_true cert; omega)))) (full_pool (plain.mp f))

theorem shift {d n h : ℕ} (cert : decide (1 < d ∧ d < n ∧ 1 ≤ h) = true)
    (b : Bad (d-1) (h-1) (one (n-1))) : Bad d h (one n) := by
  obtain ⟨hd,dn,_⟩ := of_decide_eq_true cert
  intro f
  obtain ⟨N,U,s,rfl,ht,ok⟩ := plain.mp f
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (hd.trans dn)
  have g : feasible U d h [] := ⟨s,ht,fun A a =>
    ok A (Finset.mem_powersetCard.mp a).1 (Finset.mem_powersetCard.mp a).2⟩
  have z := history_save hx hy ne (by omega : 0 < d) (by simp) g
  exact b ⟨N,U.erase x,[],by simp [tab, Finset.card_erase_of_mem hx],z⟩

theorem pathBad {D N h : ℕ} (q : ℕ) (ks : List ℕ)
    (a : (decide (1 < D-q ∧ D < N ∧ 2*q ≤ h ∧ h < N-1) &&
      pathTest (D-q) (N-q) (h-2*q) ks) = true) : Bad D h (one N) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨hd,hn,hq,hh⟩,path⟩ := a
  intro f
  apply path_sound path hd (by omega) (N-q) q le_rfl
  constructor
  · rw [Nat.sub_add_cancel (by omega : q ≤ D),Nat.sub_add_cancel (by omega : q ≤ N),
      Nat.sub_add_cancel hq]
    exact plain.mp f
  · omega

theorem done {d n : ℕ} (a : Bad d (n-2) (one n)) (hd : 0 < d) : Exact d n :=
  finish (fun x => a (plain.mpr (pool_full x hd)))

theorem relax {d h k : ℕ} {w : Profile} (b : Bad d k w) (s : h ≤ k) : Bad d h w := by
  rintro ⟨n,U,ps,e,t,v,ok⟩
  exact b ⟨n,U,ps,e,t,v.trans s,ok⟩
end GroupCutoff.Strategy.Profile
