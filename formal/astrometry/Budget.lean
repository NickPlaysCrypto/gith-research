import Mathlib

/- One scalar per visit. Two fixed curves, an arbitrary constant offset for
each, symmetric hard error bounds per visit, and q arbitrary values per fit.
These are statements about identifiability, not frequency guarantees. -/
namespace VisitBudget
open Finset

variable {ι : Type} [DecidableEq ι]

def compatible (s : Finset ι) (p e y : ι → ℝ) (q : ℕ) : Prop :=
  ∃ (g : ℝ) (bad : Finset ι), bad.card ≤ q ∧ ∀ i ∈ s, i ∉ bad → |y i - g - p i| ≤ e i

def distinguish (s : Finset ι) (p r e f : ι → ℝ) (q : ℕ) : Prop :=
  ¬ ∃ y, compatible s p e y q ∧ compatible s r f y q

noncomputable def misses (s : Finset ι) (p r e f : ι → ℝ) (d : ℝ) :=
  s.filter (fun i => e i + f i < |p i-r i-d|)

theorem criterion (s : Finset ι) (p r e f : ι → ℝ) (q : ℕ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i) :
    distinguish s p r e f q ↔ ∀ d, 2*q < (misses s p r e f d).card := by
  constructor
  · intro sep d
    by_contra! h
    let m := misses s p r e f d
    obtain ⟨a,sub,cnt⟩ := exists_subset_card_eq (min_le_right q m.card)
    have small : (m \ a).card ≤ q := by
      rw [card_sdiff_of_subset sub,cnt]
      change m.card ≤ 2*q at h
      omega
    let y := fun i => if i ∈ a then r i + d else if i ∈ m then p i else
      max (p i - e i) (r i + d - f i)
    have both : ∀ i ∈ s, i ∉ m →
        |p i-r i-d| ≤ e i + f i := by
      intro i si ni
      exact le_of_not_gt (fun hi => ni (mem_filter.mpr ⟨si,hi⟩))
    apply sep
    refine ⟨y,⟨0,a,by omega,?_⟩,⟨d,m \ a,small,?_⟩⟩
    · intro i si ai
      simp only [y,if_neg ai,sub_zero]
      split
      · simpa using he i
      · rename_i ni
        obtain ⟨lo,hi⟩ := abs_le.mp (both i si ni)
        have ha := le_max_left (p i - e i) (r i + d - f i)
        have hb : max (p i - e i) (r i + d - f i) ≤ p i + e i :=
          max_le (by linarith [he i]) (by linarith)
        rw [abs_le]
        constructor <;> linarith
    · intro i si bi
      by_cases ai : i ∈ a
      · simp only [y,if_pos ai]
        rw [show r i + d - d - r i = 0 by ring, abs_zero]
        exact hf i
      have ni : i ∉ m := fun h' => bi (mem_sdiff.mpr ⟨h',ai⟩)
      simp only [y,if_neg ai,if_neg ni]
      obtain ⟨lo,hi⟩ := abs_le.mp (both i si ni)
      have ha := le_max_right (p i - e i) (r i + d - f i)
      have hb : max (p i - e i) (r i + d - f i) ≤ r i + d + f i :=
        max_le (by linarith) (by linarith [hf i])
      rw [abs_le]
      constructor <;> linarith
  · rintro h ⟨y,⟨g,a,ca,ha⟩,⟨j,b,cb,hb⟩⟩
    have sub : misses s p r e f (j-g) ⊆ a ∪ b := by
      intro i hi
      obtain ⟨si,hit⟩ := mem_filter.mp hi
      by_contra ni
      obtain ⟨na,nb⟩ := not_or.mp (mt mem_union.mpr ni)
      apply (not_le_of_gt hit)
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (ha i si na),abs_le.mp (hb i si nb)]
    have le := (card_le_card sub).trans (card_union_le a b)
    have gt := h (j-g)
    omega

/-- Choose at most k points preserving every strict lower tail up to count k. -/
theorem tail (s : Finset ι) (x : ι → ℝ) (k : ℕ) :
    ∃ t ⊆ s, t.card ≤ k ∧ ∀ c : ℝ, (t.filter (fun i => x i < c)).card < k →
      ∀ i ∈ s, x i < c → i ∈ t := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨∅,empty_subset _,by simp,by simp⟩
    obtain ⟨a,sa,least⟩ := s.exists_min_image x h
    obtain ⟨t,ts,tc,prop⟩ := ih (s.erase a)
    have nt : a ∉ t := fun at' => (mem_erase.mp (ts at')).1 rfl
    refine ⟨insert a t,insert_subset sa (ts.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem nt]
      omega
    · intro c small i si xi
      have ac := lt_of_le_of_lt (least i si) xi
      rw [filter_insert,if_pos ac,card_insert_of_notMem (fun h' => nt (mem_filter.mp h').1)] at small
      by_cases eq : i = a
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (prop c (by omega) i (mem_erase.mpr ⟨eq,si⟩) xi))

theorem lower (s : Finset ι) (p r e f : ι → ℝ) (q : ℕ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (h : distinguish s p r e f q) : 2*q+2 ≤ s.card := by
  have all := (criterion s p r e f q he hf).mp h
  rcases s.eq_empty_or_nonempty with h0|⟨i,si⟩
  · simpa [h0,misses] using all 0
  have sub : misses s p r e f (p i-r i) ⊂ s := by
    apply filter_ssubset.mpr
    refine ⟨i,si,?_⟩
    simpa using add_nonneg (he i) (hf i)
  have lt := card_lt_card sub
  have bound := all (p i-r i)
  omega

theorem compress (s : Finset ι) (p r e f : ι → ℝ) (q : ℕ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (h : distinguish s p r e f q) :
    ∃ t ⊆ s, t.card ≤ 4*q+2 ∧ distinguish t p r e f q := by
  obtain ⟨a,sa,ca,pa⟩ := tail s (fun i => p i-r i+(e i+f i)) (2*q+1)
  obtain ⟨b,sb,cb,pb⟩ := tail s (fun i => -(p i-r i)+(e i+f i)) (2*q+1)
  refine ⟨a ∪ b,union_subset sa sb,?_,(criterion _ _ _ _ _ _ he hf).mpr ?_⟩
  · have := card_union_le a b
    omega
  · intro d
    by_contra! small
    have la : a.filter (fun i => p i-r i+(e i+f i) < d) ⊆ misses (a ∪ b) p r e f d := by
      intro i hi
      obtain ⟨ai,less⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_union.mpr (Or.inl ai),
        by linarith [neg_le_abs (p i-r i-d)]⟩
    have lb : b.filter (fun i => -(p i-r i)+(e i+f i) < -d) ⊆ misses (a ∪ b) p r e f d := by
      intro i hi
      obtain ⟨bi,less⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_union.mpr (Or.inr bi),
        by linarith [le_abs_self (p i-r i-d)]⟩
    have ka := pa d (Nat.lt_succ_of_le ((card_le_card la).trans small))
    have kb := pb (-d) (Nat.lt_succ_of_le ((card_le_card lb).trans small))
    have sub : misses s p r e f d ⊆ misses (a ∪ b) p r e f d := by
      intro i hi
      obtain ⟨si,more⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_union.mpr ?_,more⟩
      rcases lt_abs.mp more with pos|neg
      · exact Or.inr (kb i si (by linarith))
      · exact Or.inl (ka i si (by linarith))
    exact (not_lt_of_ge ((card_le_card sub).trans small))
      ((criterion _ _ _ _ _ _ he hf).mp h d)

/-- One schedule works simultaneously for all scales separated by at least
δ on the same shape. Both fitted zero points can still move independently. -/
theorem uniform (s : Finset ι) (v e f : ι → ℝ) (q : ℕ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i) (δ : ℝ) (hδ : 0 < δ) :
    distinguish s (fun i => δ*v i) (fun _ => 0) e f q ↔
      ∀ a b : ℝ, δ ≤ |a-b| →
        distinguish s (fun i => a*v i) (fun i => b*v i) e f q := by
  constructor
  · intro sep a b hab
    have hn : a-b ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hab)
    apply (criterion s _ _ e f q he hf).mpr
    intro d
    apply lt_of_lt_of_le ((criterion s _ _ e f q he hf).mp sep (δ*(d/(a-b))))
    apply card_le_card
    intro i hi
    obtain ⟨si,lt⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨si, lt_of_lt_of_le lt ?_⟩
    rw [sub_zero, ← mul_sub, abs_mul, abs_of_pos hδ]
    have eq : a*v i - b*v i - d = (a-b)*(v i - d/(a-b)) := by
      rw [mul_sub, mul_div_cancel₀ _ hn, sub_mul]
    rw [eq, abs_mul]
    exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  · intro all
    simpa using all δ 0 (by simpa using le_abs_self δ)

/- An envelope null has no phase information. Each null prediction may
be anywhere in [-C,C] around a common offset, so with error w the null
interval has radius C+w. The alternative has centred values v and error w.
No calendar or spectral assumptions are inferred from these lemmas. -/

/-- A curve of amplitude at most 2(C+2w) needs at least 4q+2 visits
to distinguish it from this null, even with perfectly chosen dates. -/
theorem envelope_lower (s : Finset ι) (v : ι → ℝ) (q : ℕ)
    (C w : ℝ) (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hv : ∀ i ∈ s, |v i| ≤ 2*(C+2*w))
    (h : distinguish s v (fun _ => 0) (fun _ => w) (fun _ => C+w) q) :
    4*q+2 ≤ s.card := by
  have key := (criterion s _ _ _ _ q (fun _ => hw) (fun _ => add_nonneg hc hw)).mp h
  let m := misses s v (fun _ => 0) (fun _ => w) (fun _ => C+w)
  have hp : 2*q < (m (C+2*w)).card := key _
  have hn : 2*q < (m (-(C+2*w))).card := key _
  have dis : Disjoint (m (C+2*w)) (m (-(C+2*w))) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨si,p⟩ := mem_filter.mp hi
    have n := (mem_filter.mp hj).2
    obtain ⟨lo,hi'⟩ := abs_le.mp (hv i si)
    rcases lt_abs.mp p with l|l <;> rcases lt_abs.mp n with r|r <;> linarith
  have sub : (m (C+2*w)) ∪ (m (-(C+2*w))) ⊆ s :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis] at count
  omega

/-- Enough visits near each extremum separate every such curve.
The visits need not attain the exact extrema or share identical phases. -/
theorem envelope_peaks (s : Finset ι) (v : ι → ℝ) (q : ℕ)
    (C w : ℝ) (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hp : 2*q < (s.filter (fun i => C+2*w < v i)).card)
    (hn : 2*q < (s.filter (fun i => v i < -(C+2*w))).card) :
    distinguish s v (fun _ => 0) (fun _ => w) (fun _ => C+w) q := by
  apply (criterion s _ _ _ _ q (fun _ => hw) (fun _ => add_nonneg hc hw)).mpr
  intro d
  rcases le_total d 0 with le|ge
  · apply lt_of_lt_of_le hp
    apply card_le_card
    intro i hi
    obtain ⟨si,above⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨si, by linarith [le_abs_self (v i - 0 - d)]⟩
  · apply lt_of_lt_of_le hn
    apply card_le_card
    intro i hi
    obtain ⟨si,below⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨si, by linarith [neg_le_abs (v i - 0 - d)]⟩

end VisitBudget
