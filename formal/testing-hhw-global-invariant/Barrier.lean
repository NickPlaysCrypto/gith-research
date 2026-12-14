import Interval
import Blind
open Finset
namespace GroupCutoff.Strategy.Global
open GroupCutoff.Strategy.Exchange

theorem thin (n d q : ℕ) (sparse : 2*d+1 ≤ n) (le : q ≤ d) :
    2^q * (n-q).choose (d-q) ≤ n.choose d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have step := Nat.choose_le_succ_of_lt_half_left (r := d-(q+1)) (n := n-(q+1)) (by omega)
    apply le_trans _ (ih (by omega))
    rw [pow_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    have eq : (n-q).choose (d-q) = (n-(q+1)).choose (d-(q+1)) +
        (n-(q+1)).choose (d-(q+1)+1) := by
      rw [← Nat.choose_succ_succ',show n-(q+1)+1 = n-q by omega,show d-(q+1)+1 = d-q by omega]
    omega

theorem triple_floor (d : ℕ) (pos : 0 < d) (B : Items (3*d+2)) (hb : B.card = 3) :
    2 * (3*d+1).choose (d-1) ≤ (family univ d [B]).card := by
  rw [triple_size d B hb,population]
  cases d with
  | zero => omega
  | succ k =>
    let m := 3*k+2
    rw [show 3*(k+1)+2 = m+1+1+1 by unfold m; omega,
        show 3*(k+1)+1 = m+1+1 by unfold m; omega,
        show 3*(k+1)-1 = m by unfold m; omega,Nat.add_sub_cancel]
    have a : (m+1+1).choose k ≤ (m+1).choose k + m.choose k := by
      cases k with
      | zero => simp
      | succ j =>
        have ht : 2*m.choose j ≤ m.choose (j+1) := by
          apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
          rw [Nat.choose_succ_right_eq, mul_comm 2,mul_assoc]
          exact Nat.mul_le_mul_left _ (by unfold m; omega)
        have u : (m+1).choose j ≤ 2*m.choose j := by
          cases j with
          | zero => simp
          | succ l =>
            rw [Nat.choose_succ_succ']
            have eq := Nat.choose_le_succ_of_lt_half_left (r := l) (n := m) (by unfold m; omega)
            omega
        rw [Nat.choose_succ_succ' (m+1) j]
        omega
    rw [Nat.choose_succ_succ' (m+1+1) k,Nat.choose_succ_succ' (m+1) k,
        Nat.choose_succ_succ' m k]
    omega

theorem fixed_cap {n d q : ℕ} {F Y : Finset (Items n)} {A : Items n} {w : Items n → ℕ}
    (layer : ∀ x ∈ F, x.card = d) (cert : Robust F A Y q w)
    (nonzero : 0 < ∑ y ∈ Y, w y) :
    q ≤ d ∧ (∑ y ∈ Y, w y) ≤ (n-q).choose (d-q) := by
  obtain ⟨y,hy,wy⟩ : ∃ y ∈ Y, 0 < w y := by
    by_contra! e
    have eq := sum_eq_zero (s := Y) (f := w) (fun y hy => Nat.eq_zero_of_le_zero (e y hy))
    omega
  have qa : q ≤ A.card := by
    by_contra! h
    obtain ⟨x,m⟩ := card_pos.mp (wy.trans_le (cert y hy A (Subset.refl _) h.le))
    exact (mem_filter.mp m).2.2.1 (mem_filter.mp m).2.2.2
  obtain ⟨T,ta,tc⟩ := exists_subset_card_eq qa
  obtain ⟨x,m⟩ := card_pos.mp (wy.trans_le (cert y hy T ta tc.le))
  have qm := card_le_card (mem_filter.mp m).2.2.2
  rw [tc,layer x (mem_filter.mp m).1] at qm
  refine ⟨qm,?_⟩
  let D := F.filter fun X => T ⊆ X
  have small : Robust D A Y 0 w := by
    intro z hz V _ vz
    apply (cert z hz T ta tc.le).trans
    apply card_le_card
    intro X h
    obtain ⟨f,eq,miss,tx⟩ := mem_filter.mp h
    have e : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero vz)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨f,tx⟩,eq,miss,e ▸ empty_subset _⟩
  apply (total small).trans
  let L := ((univ : Items n) \ T).powersetCard (d-q)
  have sz : L.card = (n-q).choose (d-q) := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),tc,card_fin]
  rw [← sz]
  apply card_le_card_of_injOn (fun X => X \ T)
  · intro X m
    obtain ⟨xf,tx⟩ := mem_filter.mp m
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    · rw [card_sdiff_of_subset tx,tc,layer X xf]
  · intro X hx Z hz eq
    have a := sdiff_union_of_subset (mem_filter.mp hx).2
    have b := sdiff_union_of_subset (mem_filter.mp hz).2
    exact a.symm.trans ((congrArg (fun D => D ∪ T) eq).trans b)

/-- Even after arbitrary restrictions and a fresh choice of core and tags,
no single fibre bound exceeds the original number of triple inputs. -/
theorem barrier {d q : ℕ} {B A : Items (3*d+2)} {F Y : Finset (Items (3*d+2))}
    {w : Items (3*d+2) → ℕ} (hb : B.card = 3)
    (sub : F ⊆ family univ d [B]) (cert : Robust F A Y q w) :
    2^q * (∑ y ∈ Y, w y) ≤ (family univ d [B]).card := by
  cases q with
  | zero => simpa using (total cert).trans (card_le_card sub)
  | succ q =>
    by_cases h : (∑ y ∈ Y, w y) = 0
    · simp [h]
    obtain ⟨qd,cap⟩ := fixed_cap (d := d)
      (fun x m => ((family_iff ..).mp (sub m)).2.1) cert (Nat.pos_of_ne_zero h)
    apply le_trans (Nat.mul_le_mul_left _ cap)
    apply le_trans _ (triple_floor d (by omega) B hb)
    rw [pow_succ',mul_assoc,show 3*d+2-(q+1)=3*d+1-q by omega,show d-(q+1)=d-1-q by omega]
    exact Nat.mul_le_mul_left _ (thin _ _ _ (by omega) (by omega))

end GroupCutoff.Strategy.Global
