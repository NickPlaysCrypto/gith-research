import Graph

/-! Discounted observables of unbounded counts. A failure label carries the
missing mass. Discount inputs are direct coin biases and may equal one. -/
noncomputable section
namespace CountDiscount
open CountLaw CountFactory CountWords CountBlocks CountSemilinear Finset
open scoped Classical
variable {I L H : Type} [Fintype I] [Fintype L] [Fintype H]

def level (x : I ⊕ I → ℝ) (i : I) := x (.inl i)
def disc (x : I ⊕ I → ℝ) (i : I) := x (.inr i)
def thin (x : I ⊕ I → ℝ) (i : I) := level x i * disc x i
def discounted (a : (I → ℕ) → L) (g : L → ℝ) (p t : I → ℝ) :=
  ∑' v, g (a v) * mon v t * law p v

omit [Fintype L] in
theorem discountLaw (a : (I → ℕ) → L) (g : L → ℝ) (x : I ⊕ I → ℝ) :
    discounted a g (level x) (disc x) * stop (thin x) =
      observe a g (thin x) * stop (level x) := by
  unfold discounted observe
  rw [← tsum_mul_right, ← tsum_mul_right]
  apply tsum_congr
  intro v
  have he : mon v (thin x) = mon v (level x) * mon v (disc x) := by
    simp only [mon,thin,mul_pow,prod_mul_distrib]
  rw [law,law,he]
  ring

omit [Fintype I] in
theorem bothThin (i : I) : Both (fun x => thin x i) :=
  bothMul (bothVar (Sum.inl i)) (bothVar (Sum.inr i))

theorem thinMon (v : I → ℕ) : Both (fun x => mon v (thin x)) :=
  bothProd univ (fun i x => thin x i ^ v i) (fun i _ => bothPow (bothThin i) _)

theorem thinDen (S : Finset (I → ℕ)) : Both (fun x => den S (thin x)) :=
  bothProd S (fun v x => 1-mon v (thin x)) (fun v _ => bothCompl (thinMon v))

omit [Fintype I] in
theorem stopPart (S : Finset I) :
    Both (fun x => ∏ i ∈ S, (1-level x i)) ∧ Both (fun x => ∏ i ∈ S, (1-thin x i)) ∧
    Virtual (fun x => (∏ i ∈ S, (1-thin x i)) - ∏ i ∈ S, (1-level x i)) := by
  have base (s : Finset I) : Both (fun x => ∏ i ∈ s, (1-level x i)) :=
    bothProd s (fun i x => 1-level x i) (fun i _ => bothCompl (bothVar (Sum.inl i)))
  have modif (s : Finset I) : Both (fun x => ∏ i ∈ s, (1-thin x i)) :=
    bothProd s (fun i x => 1-thin x i) (fun i _ => bothCompl (bothThin i))
  refine ⟨base S,modif S,?_⟩
  induction S using Finset.induction_on with
  | empty => simpa using (constant (I := I ⊕ I) 0)
  | @insert i s hi ih =>
    have e : Virtual (fun x => level x i * (1 - disc x i)) :=
      vmul (bothVar (Sum.inl i)).1 (bothVar (Sum.inr i)).2
    convert vadd (vmul (bothThin i).2 ih) (vmul e (base s).1) using 1
    funext x
    rw [prod_insert hi,prod_insert hi]
    unfold thin
    ring

def normalizer (S : Finset (I → ℕ)) (x : I ⊕ I → ℝ) := stop (thin x) * den S (thin x)

def price (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ)) :
    Option (Option H) → (I ⊕ I → ℝ) → ℝ
  | none, x => 1-normalizer S x
  | some none, x => (stop (thin x)-stop (level x)) * den S (thin x)
  | some (some h), x => stop (level x) * stop (thin x) * mon (u h) (thin x) * den (S \ T h) (thin x)

omit [Fintype H] in
theorem priced (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (z : Option (Option H)) : Virtual (price S u T z) := by
  obtain ⟨p,q,d⟩ := stopPart (univ : Finset I)
  rcases z with (_ | _ | h)
  · exact (bothMul q (thinDen S)).2
  · exact vmul d (thinDen S).1
  · exact (bothMul (bothMul (bothMul p q) (thinMon (u h))) (thinDen (S \ T h))).1

omit [Fintype L] in
theorem subtotal (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hn : ∀ v ∈ S, v ≠ 0) (hs : ∀ h, T h ⊆ S) (hb : Function.Bijective (code u T))
    (a : (I → ℕ) → L) (j : H → L) (hj : ∀ h r, a (expand (u h) (T h) r) = j h)
    (x : I ⊕ I → ℝ) (hp : Good (thin x)) (g : L → ℝ) :
    (∑ h, g (j h) * price S u T (some (some h)) x) =
      discounted a g (level x) (disc x) * normalizer S x := by
  unfold normalizer
  rw [← mul_assoc,discountLaw,integrate u T (fun h v hv => hn v (hs h hv)) hb a j hj _ _ hp,
    sum_mul,sum_mul]
  apply sum_congr rfl
  intro h _
  have hd := denPos (T h) (fun v hv => hn v (hs h hv)) _ hp
  have eq : den S (thin x) = den (S \ T h) (thin x) * den (T h) (thin x) :=
    (prod_sdiff (hs h)).symm
  rw [price,piece,eq]
  field_simp

omit [Fintype I] in
theorem thinGood (x : I ⊕ I → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1)
    (hp : Good (level x)) : Good (thin x) ∧ ∀ i, thin x i ≤ level x i := by
  have h (i : I) : thin x i ≤ level x i :=
    mul_le_of_le_one_right (hp i).1 (hx (.inr i)).2
  exact ⟨fun i => ⟨mul_nonneg (hp i).1 (hx (.inr i)).1,(h i).trans_lt (hp i).2⟩,h⟩

theorem discountFactory (a : (I → ℕ) → L) (ha : ∀ l, IsSemilinearSet {v | a v = l}) :
    ∃ (W : Type) (_ : Fintype W) (s : W → I ⊕ I)
      (d : (W → Bool) → Option (Option L)) (R : ℕ),
      ∀ x : I ⊕ I → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) →
      ∀ q : ℝ, 0 ≤ q → q < 1 → (∀ i, level x i ≤ q) →
      let r := ∑ w, (d w).elim (1:ℝ) (fun _ => 0) * prob s x w
      (0 ≤ r ∧ r ≤ 1-(1-q)^R) ∧
      ∀ g : L → ℝ, HasSum (fun n : ℕ =>
        r^n * ∑ w, (d w).elim (0:ℝ) (fun z => z.elim 0 g) * prob s x w)
        (discounted a g (level x) (disc x)) := by
  obtain ⟨H,_,u,T,j,hn,hb,hj⟩ := semilinear a ha
  let S := univ.biUnion T
  have hs (h : H) : T h ⊆ S := subset_biUnion_of_mem T (mem_univ h)
  have nz : ∀ v ∈ S, v ≠ 0 := by
    intro v hv
    obtain ⟨h,_,hh⟩ := mem_biUnion.mp hv
    exact hn h v hh
  have sub := subtotal S u T nz hs hb a j hj
  have bal : ∀ x : I ⊕ I → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
      (∑ y, price S u T y x) = 1 := by
    intro x hx
    have hg : Good (level x) := fun i => ⟨(hx (.inl i)).1.le,(hx (.inl i)).2⟩
    have hp := (thinGood x (fun i => ⟨(hx i).1.le,(hx i).2.le⟩) hg).1
    have e := sub x hp (fun _ => 1)
    rw [normalizer,← mul_assoc,discountLaw] at e
    simp only [one_mul, observe, (normalized (thin x) hp).tsum_eq] at e
    rw [Fintype.sum_option,Fintype.sum_option,e,price,price,normalizer]
    ring
  obtain ⟨W,_,s,d,hd⟩ := table _ (priced S u T) bal
  let D := fun w => (d w).map (Option.map j)
  refine ⟨W,inferInstance,s,D,Fintype.card I + S.card,?_⟩
  intro x hx q _ hq he
  have hg : Good (level x) := fun i => ⟨(hx (.inl i)).1,(he i).trans_lt hq⟩
  obtain ⟨hp,hl⟩ := thinGood x hx hg
  have hlq := fun i => (hl i).trans (he i)
  have low : (1-q)^(Fintype.card I + S.card) ≤ normalizer S x := by
    rw [pow_add,normalizer]
    apply mul_le_mul _ (denLower S nz _ hp q hq hlq) (by positivity)
      (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i).2.le))
    rw [← card_univ, ← prod_const]
    exact prod_le_prod (fun _ _ => sub_nonneg.mpr hq.le)
      (fun i _ => sub_le_sub_left (hlq i) _)
  have hi : normalizer S x ≤ 1 := mul_le_one₀
    (prod_le_one (fun i _ => sub_nonneg.mpr (hp i).2.le) (fun i _ => sub_le_self _ (hp i).1))
    (denPos S nz _ hp).le (denLe S nz _ hp)
  have formula (c : ℝ) (g : L → ℝ) :
      (∑ w, (D w).elim c (fun z => z.elim 0 g) * prob s x w) =
        c * (1-normalizer S x) + discounted a g (level x) (disc x) * normalizer S x := by
    let F : Option (Option H) → ℝ := fun y => (y.map (Option.map j)).elim c (fun z => z.elim 0 g)
    change ∑ w, F (d w) * prob s x w = _
    rw [hd x F,Fintype.sum_option,Fintype.sum_option]
    change c * (1-normalizer S x) + (0 * _ + ∑ h, g (j h) * price S u T (some (some h)) x) = _
    rw [zero_mul,zero_add,sub x hp g]
  have delay : (∑ w, (D w).elim (1:ℝ) (fun _ => 0) * prob s x w) =
      1-normalizer S x := by
    have h0 : (fun _ : Option L => (0:ℝ)) = (fun z => z.elim 0 (fun _ => 0)) := by
      funext y; cases y <;> rfl
    rw [h0,formula]
    simp [discounted]
  dsimp only
  rw [delay]
  refine ⟨⟨sub_nonneg.mpr hi,sub_le_sub_left low _⟩,?_⟩
  intro g
  rw [formula,zero_mul,zero_add]
  exact retry_sum _ _ (lt_of_lt_of_le (pow_pos (sub_pos.mpr hq) _) low) hi

end CountDiscount
