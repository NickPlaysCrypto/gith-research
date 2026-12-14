import Budget

open Finset
namespace GroupCutoff.Strategy.Global
variable {n : ℕ} {F : Finset (Items n)} {k w : ℕ}

/-- Demand in units of leaves of a complete tree at the worst-case depth.
The imbalance is assessed after charging the two children. -/
def joint (a b : ℕ) := a + b + (a-b) + (b-a)

theorem joint_eq (a b : ℕ) : joint a b = 2 * max a b := by
  unfold joint
  omega

theorem joint_excess (F : Finset (Items n)) (Q : Items n) {a b : ℕ}
    (lo : (F.filter fun X => Disjoint X Q).card ≤ a)
    (hi : (F.filter fun X => ¬ Disjoint X Q).card ≤ b) :
    joint a b = F.card + (a - (F.filter fun X => Disjoint X Q).card) +
      (b - (F.filter fun X => ¬ Disjoint X Q).card) + (a-b) + (b-a) := by
  have := card_filter_add_card_filter_not (s := F) (fun X => Disjoint X Q)
  unfold joint
  omega

/-- A numeric lower certificate using at most k ordinary query levels.
Both child estimates in split refer to the very same query. A pivot
costs no ordinary levels, but consumes one level of an actual strategy. -/
inductive Load : Finset (Items n) → ℕ → ℕ → Prop
  | count {F : Finset (Items n)} {k} : Load F F.card k
  | fibre {F Y : Finset (Items n)} {A : Items n} {k q : ℕ} {v : Items n → ℕ}
      (proof : Robust F A Y q v) : Load F (max F.card (2^q * ∑ y ∈ Y, v y)) k
  | restrict {F G : Finset (Items n)} {k a : ℕ} (inc : G ⊆ F)
      (sub : Load G a k) : Load F (max F.card a) k
  | transfer {F G : Finset (Items n)} {k a q : ℕ} (step : Transfer F G q)
      (live : 1 < a) (sub : Load G a k) : Load F (max F.card (2^q * a)) k
  | pivot {F : Finset (Items n)} {x : Fin n} {D : Items n} {k a : ℕ}
      (nt : 1 < F.card) (flex : Flexible (fun A => A ∈ F) D x)
      (sub : Load (F.filter fun X => x ∈ X) a k) : Load F (max F.card (2*a)) k
  | split {F : Finset (Items n)} {k w : ℕ} (nt : 1 < F.card)
      (a b : Items n → ℕ)
      (lo : ∀ Q, Load (F.filter fun X => Disjoint X Q) (a Q) k)
      (hi : ∀ Q, Load (F.filter fun X => ¬ Disjoint X Q) (b Q) k)
      (bound : ∀ Q, (F.filter fun X => Disjoint X Q).Nonempty →
        (F.filter fun X => ¬ Disjoint X Q).Nonempty → w ≤ joint (a Q) (b Q)) :
      Load F (max F.card w) (k+1)

theorem load_sound (p : Load F w k) (s : Strategy n) (ok : solves s F) :
    w ≤ 2^s.height := by
  induction p generalizing s with
  | count => exact family_capacity s _ ok
  | fibre proof => exact max_le (family_capacity s _ ok) (robust_bound s ok proof)
  | restrict inc _ ih =>
    exact max_le (family_capacity s _ ok) (ih s (fun x hx => ok x (inc hx)))
  | @transfer F G k a q step live _ ih =>
    refine max_le (family_capacity s _ ok) ?_
    obtain ⟨t,ht,good⟩ := step.save s ok
    have v := ih t good
    have p : 0 < t.height := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,pow_zero] at v
      omega
    calc
      2^q * a ≤ 2^q * 2^t.height := Nat.mul_le_mul_left _ v
      _ = 2^(q + t.height) := (pow_add ..).symm
      _ ≤ 2^s.height := Nat.pow_le_pow_right (by decide) (by omega)
  | @pivot F x D k a nt flex _ ih =>
    refine max_le (family_capacity s _ ok) ?_
    obtain ⟨t,ht,good⟩ := pivot_save s _ flex ok
    have z := ih t (fun X m => good X (mem_filter.mp m).1 (mem_filter.mp m).2)
    obtain ⟨_,_,_,_,_,_,_,pos⟩ := first_split s ok nt
    calc
      2*a ≤ 2 * 2^t.height := Nat.mul_le_mul_left _ z
      _ = 2^(t.height+1) := by rw [pow_succ,mul_comm]
      _ ≤ 2^s.height := Nat.pow_le_pow_right (by decide) (by omega)
  | split nt a b _ _ bound il ir =>
    refine max_le (family_capacity s _ ok) ?_
    obtain ⟨Q,l,r,u,v,left,right,ht⟩ := first_split s ok nt
    have one := il Q l left
    have two := ir Q r right
    apply (bound Q u v).trans
    rw [joint_eq]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ (max_le
      (one.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
      (two.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))))

/-- Both siblings of Q inherit their endpoint bounds throughout [I,J].
This allows the two families of blocking pools to be enumerated separately. -/
theorem interval_load {I J Q : Items n} {a b : ℕ} (small : I ⊆ Q) (large : Q ⊆ J)
    (neg : Load (F.filter fun X => Disjoint X J) a k)
    (pos : Load (F.filter fun X => ¬ Disjoint X I) b k) :
    Load (F.filter fun X => Disjoint X Q)
      (max (F.filter fun X => Disjoint X Q).card a) k ∧
    Load (F.filter fun X => ¬ Disjoint X Q)
      (max (F.filter fun X => ¬ Disjoint X Q).card b) k := by
  constructor
  · refine .restrict ?_ neg
    intro X m
    obtain ⟨xf,miss⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨xf,Disjoint.mono_right large miss⟩
  · refine .restrict ?_ pos
    intro X m
    obtain ⟨xf,hit⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨xf,fun miss => hit (Disjoint.mono_right small miss)⟩

/-- A single reserve works even if y occurs in more rows than x.
This is the asymmetric condition used in the eight-mark graph. -/
theorem dominate_one {U : Items n} {ps : List (Items n)} {x y : Fin n} {d h : ℕ}
    (xu : x ∈ U) (yu : y ∈ U) (ne : y ≠ x) (hd : 0 < d)
    (dom : ∀ p ∈ ps, x ∈ p → y ∈ p) (can : feasible U d h ps) :
    feasible (U \ {x}) (d-1) (h-1) (keepRows {x} ps) := by
  have cov : covered {x} y ps := by
    intro p hp
    by_cases xp : x ∈ p
    · right
      have sub : insert y ({x} : Items n) ⊆ p :=
        insert_subset (dom p hp xp) (singleton_subset_iff.mpr xp)
      rw [inter_eq_left.mpr sub,card_insert_of_notMem (by simpa using ne),card_singleton]
    · exact Or.inl (disjoint_singleton_left.mpr xp)
  simpa using retained (singleton_subset_iff.mpr xu) yu (by simpa using ne)
    (by rw [card_singleton]; omega) cov can

end GroupCutoff.Strategy.Global
