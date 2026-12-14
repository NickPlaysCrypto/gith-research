import Tree
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d : ℕ} {U A : Items n} {ps : List (Items n)}

noncomputable def toll (K : Type) [Field K] (A U : Items n) (ps : List (Items n)) (Q : Items n) :=
  let r := (incidence K A ps.toFinset).rank
  if r < A.card then 2 ^ (A.card - 1 - r) * (U ∩ Q).card else 0

/-- One exchange into each site of a negative pool. Its positive sibling must
carry all these alternatives after the same number of interior commitments. -/
theorem sibling_toll (K : Type) [Field K] (ha : A ∈ family U d ps)
    (Q : Items n) (neg : Disjoint A Q) :
    Cert (family U d (Q::ps)) (toll K A U ps Q) := by
  obtain ⟨au,ad,hit⟩ := (family_iff ..).mp ha
  subst d
  let r := (incidence K A ps.toFinset).rank
  change Cert _ (if r < A.card then _ else _)
  split
  case isFalse => exact .restrict (Subset.refl _) (Nat.zero_le _) (.count _)
  case isTrue lt =>
    obtain ⟨C,ca,ch,cr⟩ := rank_cover K (P := ps.toFinset) (A := A)
      (fun p hp => hit p (List.mem_toFinset.mp hp))
    let Y := (U ∩ Q).image fun i => ({i} : Items n)
    let q := A.card - 1 - r
    have sub : ∀ y ∈ Y, unmet (Q::ps) y ⊆ ps.toFinset := by
      intro y hy p hp
      obtain ⟨i,iq,rfl⟩ := mem_image.mp hy
      obtain ⟨m,hp⟩ := mem_filter.mp hp
      rcases List.mem_cons.mp (List.mem_toFinset.mp m) with e|e
      · subst p
        exact False.elim (disjoint_left.mp hp (mem_singleton_self i) (mem_inter.mp iq).2)
      · exact List.mem_toFinset.mpr e
    have ok : ∀ y ∈ Y, eligible A U A.card (Q::ps) y := by
      intro y hy
      refine ⟨?_,?_,?_,fun p hp => hit p (List.mem_toFinset.mp (sub y hy hp))⟩
      all_goals obtain ⟨i,iq,rfl⟩ := mem_image.mp hy
      · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_inter.mp iq).1,
          fun ia => disjoint_left.mp neg ia (mem_inter.mp iq).2⟩)
      all_goals rw [card_singleton]; omega
    have cert := cover_robust au ok q (fun _ => r) fun y hy =>
      ⟨C,ca,fun p hp => ch p (sub y hy hp),cr⟩
    have total_load : (∑ y ∈ Y, load A A.card q (fun _ => r) y) = (U ∩ Q).card := by
      have eq : ∀ y ∈ Y, load A A.card q (fun _ => r) y = 1 := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        have hq : A.card - r - q = 1 := by unfold q; omega
        simp [load,distance,hq]
      have sz : Y.card = (U ∩ Q).card := card_image_of_injective _ (by
        intro i j h; simpa using h)
      rw [sum_congr rfl eq]
      simp [sz]
    have p := Cert.fibre cert
    rw [total_load] at p
    exact p

noncomputable def ledger (K : Type) [Field K] (A : Items n) :
    Strategy n → Items n → List (Items n) → ℕ
  | .leaf _, _, _ => 1
  | .test Q l s, U, ps =>
      2 * if Disjoint A Q then max (ledger K A l (U \ Q) ps) (toll K A U ps Q)
          else ledger K A s U (Q :: ps)

theorem ledger_bound (K : Type) [Field K] (s : Strategy n)
    (ok : solves s (family U d ps)) (ha : A ∈ family U d ps) :
    ledger K A s U ps ≤ 2^s.height := by
  induction s generalizing U ps with
  | leaf => simp [ledger,height]
  | test Q l s il ir =>
    obtain ⟨lo,hi⟩ := children ok
    rw [absent] at lo
    have left : (2:ℕ)^l.height ≤ 2^max l.height s.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have right : (2:ℕ)^s.height ≤ 2^max l.height s.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right ..)
    rw [ledger,height,pow_succ']
    apply Nat.mul_le_mul_left
    split
    next neg =>
      have keep : A ∈ family (U \ Q) d ps := by rw [← absent]; exact mem_filter.mpr ⟨ha,neg⟩
      exact max_le ((il lo keep).trans left) ((sound (sibling_toll K ha Q neg) _ hi).trans right)
    next pos =>
      exact (ir (ps := Q :: ps) hi (mem_filter.mpr ⟨ha,pos⟩)).trans right

end GroupCutoff.Strategy.Global
