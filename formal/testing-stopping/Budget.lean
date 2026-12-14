import Reserve
import Barrier
open Finset
namespace GroupCutoff.Strategy.Global
variable {n h k d q : ℕ} {U D P S : Items n} {ps : List (Items n)}
  {F G Y : Finset (Items n)} {w : Items n → ℕ}

/-- The fixed sites support the reduced family simultaneously. Their
presence alone does not prove a time saving, which is required separately. -/
structure Transfer (F G : Finset (Items n)) (q : ℕ) : Prop where
  lift : ∃ Z : Items n, q ≤ Z.card ∧ ∀ X ∈ G, Disjoint X Z ∧ X ∪ Z ∈ F
  save : ∀ s : Strategy n, solves s F →
    ∃ t : Strategy n, t.height ≤ s.height - q ∧ solves t G

theorem retain_transfer (pu : P ⊆ U) {y : Fin n} (yu : y ∈ U) (ny : y ∉ P)
    (hd : P.card ≤ d) (cov : covered P y ps) :
    Transfer (family U d ps) (family (U \ P) (d-P.card) (keepRows P ps)) P.card := by
  constructor
  · refine ⟨P,le_rfl,?_⟩
    intro X m
    obtain ⟨u,e,hit⟩ := (family_iff ..).mp m
    obtain ⟨xu,off⟩ := subset_sdiff.mp u
    refine ⟨off,(family_iff ..).mpr ⟨union_subset xu pu,?_,?_⟩⟩
    · rw [card_union_of_disjoint off,e]; omega
    · intro p hp miss
      obtain ⟨a,b⟩ := disjoint_union_left.mp miss
      exact hit p (List.mem_filter.mpr ⟨hp,decide_eq_true b⟩) a
  · intro s ok
    exact retained pu yu ny hd cov (h := s.height) ⟨s,le_rfl,ok⟩

theorem common_transfer (ny : Y.Nonempty) (c : Common F D Y q) : Transfer F Y q := by
  constructor
  · have lt : q < D.card := by
      by_contra! le
      obtain ⟨_,_,a,b,_⟩ := c.2 D (Subset.refl _) le
      exact a b
    obtain ⟨T,td,tc⟩ := exists_subset_card_eq lt.le
    obtain ⟨Z,zd,_,tz,all⟩ := c.2 T td tc.le
    exact ⟨Z,tc ▸ card_le_card tz,fun y hy =>
      ⟨Disjoint.mono_right zd (c.1 y hy),by rw [union_comm];exact all y hy⟩⟩
  · intro s ok
    obtain ⟨t,g,b⟩ := common_extract s ok ny c
    exact ⟨t,by omega,g⟩

/-- Refutation of height h, spending at most k ordinary split levels per
proof path. The number of transfer and restriction steps is unrestricted. -/
inductive Deny : Finset (Items n) → ℕ → ℕ → Prop
  | count {F : Finset (Items n)} {h k : ℕ} (over : 2^h < F.card) : Deny F h k
  | fibre {F Y : Finset (Items n)} {D : Items n} {q h k : ℕ} {w : Items n → ℕ}
      (cert : Robust F D Y q w) (over : 2^h < 2^q * ∑ y ∈ Y, w y) : Deny F h k
  | carry {F G : Finset (Items n)} {h k q : ℕ} (step : Transfer F G q)
      (proof : Deny G h k) : Deny F (h+q) k
  | split {F : Finset (Items n)} {h k : ℕ} (nt : 1 < F.card)
      (side : Items n → Bool)
      (cases : ∀ Q : Items n, (F.filter fun X => Disjoint X Q).Nonempty →
        (F.filter fun X => ¬ Disjoint X Q).Nonempty →
        Deny (if side Q then F.filter fun X => Disjoint X Q
               else F.filter fun X => ¬ Disjoint X Q) h k) : Deny F (h+1) (k+1)

theorem first_split (s : Strategy n) (ok : solves s F) (nt : 1 < F.card) :
    ∃ (Q : Items n) (l r : Strategy n),
      (F.filter fun X => Disjoint X Q).Nonempty ∧
      (F.filter fun X => ¬ Disjoint X Q).Nonempty ∧
      solves l (F.filter fun X => Disjoint X Q) ∧
      solves r (F.filter fun X => ¬ Disjoint X Q) ∧
      max l.height r.height + 1 ≤ s.height := by
  induction s with
  | leaf a =>
    have u := family_capacity (leaf a) _ ok
    simp only [height,pow_zero] at u
    omega
  | test Q l r il ir =>
    obtain ⟨lo,hi⟩ := children ok
    rw [height]
    by_cases a : (F.filter fun X => Disjoint X Q).Nonempty
    · by_cases b : (F.filter fun X => ¬ Disjoint X Q).Nonempty
      · exact ⟨Q,l,r,a,b,lo,hi,le_rfl⟩
      obtain ⟨p,u,v,c,e,f,g,t⟩ := il (fun x hx => lo x (mem_filter.mpr
        ⟨hx,by by_contra miss; exact b ⟨x,mem_filter.mpr ⟨hx,miss⟩⟩⟩))
      exact ⟨p,u,v,c,e,f,g,by omega⟩
    obtain ⟨p,u,v,c,e,f,g,t⟩ := ir (fun x hx => hi x (mem_filter.mpr
      ⟨hx,fun miss => a ⟨x,mem_filter.mpr ⟨hx,miss⟩⟩⟩))
    exact ⟨p,u,v,c,e,f,g,by omega⟩

theorem denial (proof : Deny F h k) (s : Strategy n) (ok : solves s F) : h < s.height := by
  induction proof generalizing s with
  | count over => exact exclude (.count _) over s ok
  | fibre cert over => exact exclude (.fibre cert) over s ok
  | carry step _ ih =>
    obtain ⟨t,b,g⟩ := step.save s ok
    have := ih t g
    omega
  | split nt side _ ih =>
    obtain ⟨Q,l,r,a,b,lo,hi,u⟩ := first_split s ok nt
    have w := ih Q a b
    split at w
    · have := w l lo; omega
    · have := w r hi; omega

end GroupCutoff.Strategy.Global
