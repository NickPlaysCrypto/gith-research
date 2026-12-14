import Residual
open Cut Finset
namespace GroupCutoff.Strategy

/-- Keep track of the tests and items debited by q disclosures. -/
def Virtual (d m h q : ℕ) : Prop :=
  Fits (d+q) (m+q) (h+2*q) ∧ (0 < q → h+2*q < m+q-1)

theorem virtual_capacity {d m h q : ℕ} (v : Virtual d m h q) (hd : 0 < d) (hm : d < m) :
    m.choose d ≤ 2^h := by
  obtain _|q := q
  · simpa using capacity v.1
  · have w := weight_bound v.1 (by omega) (v.2 (by omega)) (q+1) (by omega)
    unfold W at w
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,pow_add 2,pow_mul,
      mul_comm (2^h)] at w
    exact Nat.le_of_mul_le_mul_left w (Nat.pow_pos (by decide))

theorem actual_negative {d m h : ℕ} (a : Fits d m (h+1)) (hd : 0 < d) (dm : d < m) :
    ∃ k, m.choose d - k.choose d ≤ 2^h ∧ Fits d k h := by
  obtain ⟨n,U,s,rfl,hh,ok⟩ := a
  cases s with
  | leaf g =>
    have := depth_pos (show Fits d U.card 0 from ⟨n,U,leaf g,rfl,le_rfl,ok⟩) hd dm
    omega
  | test pool l r =>
    simp only [height] at hh
    have right := (first_pool_capacity pool l r (U.powersetCard d) h
      (by omega) (by omega) (fun A ha => ok _ (mem_powersetCard.mp ha).1 (mem_powersetCard.mp ha).2)).2
    have e : ((U.powersetCard d).filter fun A => Disjoint A pool) = (U \ pool).powersetCard d := by
      ext A
      simp only [mem_filter,mem_powersetCard,subset_sdiff]
      tauto
    have total := card_filter_add_card_filter_not (s := U.powersetCard d) (fun A => Disjoint A pool)
    rw [e,card_powersetCard,card_powersetCard] at total
    refine ⟨(U \ pool).card, by omega, n,U \ pool,l,rfl,by omega,?_⟩
    intro A ha ac
    obtain ⟨au,aq⟩ := subset_sdiff.mp ha
    simpa only [result,if_pos aq] using ok _ au ac

theorem virtual_negative {d m h q : ℕ} (v : Virtual d m (h+1) q) (hd : 1 < d) (dm : d < m) :
    ∃ k : ℕ, m.choose d - k.choose d ≤ 2^h ∧ ∃ p, Virtual d k h p := by
  induction q with
  | zero =>
    have f : Fits d m (h+1) := by simpa using v.1
    obtain ⟨k,b,a⟩ := actual_negative f (by omega) dm
    exact ⟨k,b,0,by simpa using a,by omega⟩
  | succ q ih =>
    have short := v.2 (by omega)
    have a := v.1
    rw [show h+1+2*(q+1) = h+2*(q+1)+1 by omega] at a
    rcases branches a (by omega) (by omega) with f | ⟨f,g⟩ | ⟨_,f⟩
    · exact ⟨m,by simp,q+1,f,by omega⟩
    · have w := weight_bound g (by omega) (by omega) (q+1) (by omega)
      unfold W at w
      rw [show m+(q+1)-1-(q+1) = m-1 by omega,
        show d+(q+1)-1-(q+1) = d-1 by omega, pow_add 2,pow_mul, mul_comm (2^h)] at w
      have bound : (m-1).choose (d-1) ≤ 2^h :=
        Nat.le_of_mul_le_mul_left w (Nat.pow_pos (by decide))
      have pascal := Nat.choose_succ_succ' (m-1) (d-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.sub_add_cancel (by omega : 1 ≤ d)] at pascal
      rw [show m+(q+1)-1 = m-1+(q+1) by omega] at f
      exact ⟨m-1,by omega,q+1,f,by omega⟩
    · rw [show d+(q+1)-1 = d+q by omega, show m+(q+1)-1 = m+q by omega,
        show h+2*(q+1)-1=h+1+2*q by omega] at f
      exact ih ⟨f,by omega⟩

def pathTest (d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | m,h,[] => decide (2^h < bin m d)
  | _,0,_::_ => false
  | m,h+1,k::ks => decide (d < k ∧ 2^h < bin m d - bin (k-1) d) && pathTest d k h ks

theorem path_sound {d m h : ℕ} {ks : List ℕ} (a : pathTest d m h ks = true)
    (hd : 1 < d) (dm : d < m) (M q : ℕ) (lb : m ≤ M) (v : Virtual d M h q) : False := by
  induction ks generalizing m M h q with
  | nil =>
    simp only [pathTest,decide_eq_true_eq,bin_eq] at a
    exact (not_lt_of_ge ((Nat.choose_le_choose _ lb).trans (virtual_capacity v (by omega) (by omega)))) a
  | cons k ks ih =>
    obtain _|h := h
    · simp [pathTest] at a
    simp only [pathTest,Bool.and_eq_true,decide_eq_true_eq,bin_eq] at a
    obtain ⟨j,b,p,f⟩ := virtual_negative v hd (by omega)
    refine ih a.2 a.1.1 j p ?_ f
    by_contra! bad
    have left := Nat.choose_le_choose d lb
    have right := Nat.choose_le_choose d (show j ≤ k-1 by omega)
    omega
end GroupCutoff.Strategy

namespace GroupCutoff.Strategy

def pathOK (D N q : ℕ) (ks : List ℕ) : Bool :=
  decide (1 < D-q ∧ D < N ∧ 2*q ≤ N-2) && pathTest (D-q) (N-q) (N-2-2*q) ks

theorem route {D N q : ℕ} {ks : List ℕ} (a : pathOK D N q ks = true) : Exact D N := by
  simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨hd,hn,hq⟩,path⟩ := a
  apply optimal
  intro s hs
  by_contra! short
  apply path_sound path hd (by omega) (N-q) q le_rfl
  constructor
  · rw [Nat.sub_add_cancel (by omega : q ≤ D),Nat.sub_add_cancel (by omega : q ≤ N),
      Nat.sub_add_cancel hq]
    exact ⟨N,Finset.univ,s,by simp,by omega,fun A _ hc => hs A hc⟩
  · omega
#print axioms route
end GroupCutoff.Strategy
