import Interval
open Finset
namespace GroupCutoff.Strategy.Global
variable {n q : ℕ} {D Z : Items n} {F Y : Finset (Items n)}

/-- Common interior completions across all exterior inputs allow a genuine
decision problem, rather than just the number of tags, to survive. -/
def Common (F : Finset (Items n)) (D : Items n) (Y : Finset (Items n)) (q : ℕ) :=
  (∀ y ∈ Y, Disjoint y D) ∧
  ∀ T ⊆ D, T.card ≤ q → ∃ Z ⊆ D, ¬ D ⊆ Z ∧ T ⊆ Z ∧ ∀ y ∈ Y, Z ∪ y ∈ F

def frozen (D Z : Items n) : Strategy n → Strategy n
  | .leaf X => .leaf (X \ D)
  | .test Q l r =>
    if Disjoint Z Q then .test Q (frozen D Z l) (frozen D Z r) else frozen D Z r

theorem simulate (s : Strategy n) (_zd : Z ⊆ D) (y : Items n) :
    (frozen D Z s).result y = s.result (Z ∪ y) \ D ∧
    (frozen D Z s).height ≤ s.height := by
  induction s with
  | leaf => simp [frozen,result,height]
  | test Q l r il ir =>
    by_cases h : Disjoint Z Q
    · simp only [frozen,if_true,result,disjoint_union_left,h,true_and,height]
      exact ⟨by split <;> first | exact il.1 | exact ir.1, Nat.succ_le_succ (max_le_max il.2 ir.2)⟩
    · simp only [frozen,result,disjoint_union_left,h,false_and,if_false,height]
      exact ⟨ir.1,by have := ir.2; omega⟩

theorem common_leaf (ok : solves (.leaf Z) F) (ny : Y.Nonempty)
    (c : Common F D Y (q+1)) : False := by
  obtain ⟨y,hy⟩ := ny
  obtain ⟨L,_,miss,_,load⟩ := c.2 ∅ (empty_subset _) (by simp)
  obtain ⟨i,ii,im⟩ := not_subset.mp miss
  obtain ⟨R,_,_,hr,load'⟩ := c.2 {i} (singleton_subset_iff.mpr ii) (by simp)
  have eq : L ∪ y = R ∪ y := (ok _ (load y hy)).symm.trans (ok _ (load' y hy))
  have p : i ∈ L ∪ y := eq.symm ▸ mem_union_left _ (hr (mem_singleton_self i))
  exact (mem_union.mp p).elim im (fun h => disjoint_left.mp (c.1 _ hy) h ii)

theorem common_extract (s : Strategy n) (ok : solves s F) (ny : Y.Nonempty)
    (c : Common F D Y q) : ∃ t : Strategy n, solves t Y ∧ q + t.height ≤ s.height := by
  induction s generalizing q Y F with
  | leaf X =>
    cases q with
    | succ q => exact (common_leaf ok ny c).elim
    | zero =>
      obtain ⟨Z,zd,_,_,load⟩ := c.2 ∅ (empty_subset _) (by simp)
      refine ⟨.leaf (X \ D),?_,by simp [height]⟩
      intro y hy
      have e : X = Z ∪ y := ok _ (load y hy)
      rw [result,e,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr zd,empty_union,
        sdiff_eq_self_of_disjoint (c.1 y hy)]
  | test Q l r il ir =>
    obtain ⟨lo,hi⟩ := children ok
    by_cases hit : ¬ Disjoint D Q
    · cases q with
      | zero =>
        obtain ⟨Z,zd,_,_,load⟩ := c.2 ∅ (empty_subset _) (by simp)
        refine ⟨frozen D Z (.test Q l r),?_,by simpa using (simulate (.test Q l r) zd ∅).2⟩
        intro y hy
        rw [(simulate (.test Q l r) zd y).1,ok _ (load y hy),union_sdiff_distrib,
          sdiff_eq_empty_iff_subset.mpr zd,empty_union,sdiff_eq_self_of_disjoint (c.1 y hy)]
      | succ q =>
        obtain ⟨i,id,iq⟩ := not_disjoint_iff.mp hit
        have cp : Common (F.filter fun X => ¬ Disjoint X Q) D Y q := by
          refine ⟨c.1,?_⟩
          intro T td sz
          obtain ⟨L,ld,m,lr,load⟩ := c.2 (insert i T) (insert_subset id td)
            ((card_insert_le ..).trans (Nat.succ_le_succ sz))
          obtain ⟨a,b⟩ := insert_subset_iff.mp lr
          exact ⟨L,ld,m,b,fun y hy => mem_filter.mpr ⟨load y hy,
            not_disjoint_iff.mpr ⟨i,mem_union_left _ a,iq⟩⟩⟩
        obtain ⟨t,sol,h⟩ := ir hi ny cp
        exact ⟨t,sol,by rw [height]; omega⟩
    · have off := not_not.mp hit
      have divide (P : Prop → Prop) [DecidablePred (fun X : Items n => P (Disjoint X Q))] :
          Common (F.filter fun X => P (Disjoint X Q)) D
            (Y.filter fun y => P (Disjoint y Q)) q := by
        refine ⟨fun y hy => c.1 y (mem_filter.mp hy).1,?_⟩
        intro T td tq
        obtain ⟨L,ld,m,lr,load⟩ := c.2 T td tq
        refine ⟨L,ld,m,lr,?_⟩
        intro y hy
        obtain ⟨a,b⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨load y a, by simpa only [disjoint_union_left,Disjoint.mono_left ld off,true_and] using b⟩
      by_cases neg : ∀ y ∈ Y, Disjoint y Q
      · have cp := divide (fun p => p)
        rw [filter_true_of_mem neg] at cp
        obtain ⟨t,sol,h⟩ := il lo ny cp
        exact ⟨t,sol,by rw [height]; omega⟩
      by_cases pos : ∀ y ∈ Y, ¬ Disjoint y Q
      · have cp := divide Not
        rw [filter_true_of_mem pos] at cp
        obtain ⟨t,sol,h⟩ := ir hi ny cp
        exact ⟨t,sol,by rw [height]; omega⟩
      push Not at pos neg
      obtain ⟨a,ay,aq⟩ := pos
      obtain ⟨b,by',bq⟩ := neg
      obtain ⟨u,us,uh⟩ := il lo ⟨a,mem_filter.mpr ⟨ay,aq⟩⟩ (divide (fun p => p))
      obtain ⟨v,vs,vh⟩ := ir hi ⟨b,mem_filter.mpr ⟨by',bq⟩⟩ (divide Not)
      refine ⟨.test Q u v,?_,by rw [height,height]; omega⟩
      intro y hy
      rw [result]
      split
      next t => exact us _ (mem_filter.mpr ⟨hy,t⟩)
      next t => exact vs _ (mem_filter.mpr ⟨hy,t⟩)

theorem product_bound (s : Strategy n) (ok : solves s F) (ny : Y.Nonempty)
    (c : Common F D Y q) {a : ℕ} (proof : Cert Y a) :
    2^q * a ≤ 2^s.height := by
  obtain ⟨t,sol,h⟩ := common_extract s ok ny c
  apply le_trans (Nat.mul_le_mul_left _ (sound proof t sol))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) h
end GroupCutoff.Strategy.Global
