import Joint

open Finset
namespace GroupCutoff.Strategy.Sparse

/-- Each positive row is a mask of live sites. -/
structure State where
  n : ℕ
  d : ℕ
  h : ℕ
  rows : List ℕ

abbrev Points := Finset ℕ
def At (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def mask (n r : ℕ) := (range n).filter (fun i => r.testBit i = true)
def Hit (X : Points) (r : ℕ) := ∃ i ∈ X, r.testBit i = true
def FitsRows (X : Points) (rs : List ℕ) := ∀ r ∈ rs, Hit X r
def Live (w : State) (X : Points) := X ⊆ range w.n ∧ X.card = w.d ∧ FitsRows X w.rows
def Label {u : ℕ} (n : ℕ) (f : ℕ → Fin u) := ∀ i < n, ∀ j < n, f i = f j → i = j
def Correct {u : ℕ} (w : State) (f : ℕ → Fin u) (s : Strategy u) :=
  ∀ X, Live w X → s.result (X.image f) = X.image f
def Bad (w : State) := ∀ {u : ℕ} (f : ℕ → Fin u), Label w.n f →
  ∀ s : Strategy u, s.height ≤ w.h → Correct w f s → False

variable {u n i j r p : ℕ} {f : ℕ → Fin u} {X Y : Points} {w : State}
theorem inj_on (hf : Label n f) (s : X ⊆ range n) : Set.InjOn f (X : Set ℕ) :=
  fun a ha b hb eq => hf a (mem_range.mp (s ha)) b (mem_range.mp (s hb)) eq

theorem image_inj (hf : Label n f) (sx : X ⊆ range n) (sy : Y ⊆ range n)
    (eq : X.image f = Y.image f) : X = Y := by
  ext i
  constructor
  · intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp (eq ▸ mem_image_of_mem f m : f i ∈ Y.image f)
    rwa [← hf j (mem_range.mp (sy hj)) i (mem_range.mp (sx m)) e]
  · intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem f m : f i ∈ X.image f)
    rwa [← hf j (mem_range.mp (sx hj)) i (mem_range.mp (sy m)) e]

theorem mask_mem : i ∈ mask n r ↔ i < n ∧ r.testBit i = true := by simp [mask]

theorem image_hit (hf : Label n f) (sx : X ⊆ range n) :
    ¬ Disjoint (X.image f) ((mask n r).image f) ↔ Hit X r := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨a,m,b⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨j,hj,e⟩ := mem_image.mp b
    have a := mask_mem.mp hj
    exact ⟨i,hi,hf j a.1 i (mem_range.mp (sx hi)) e ▸ a.2⟩
  · rintro ⟨i,m,b⟩
    exact ⟨f i,mem_image_of_mem f m,mem_image_of_mem f (mask_mem.mpr ⟨mem_range.mp (sx m),b⟩)⟩

def rowsAt (n : ℕ) (f : ℕ → Fin u) (rows : List ℕ) :=
  rows.map fun r => (mask n r).image f

theorem decode (hf : Label n f) {A : Items u} {d : ℕ} {rs : List ℕ} {h : ℕ}
    (mem : A ∈ family ((range n).image f) d (rowsAt n f rs)) :
    ∃ X, Live ⟨n,d,h,rs⟩ X ∧ X.image f = A := by
  obtain ⟨sub,size,hit⟩ := (family_iff ..).mp mem
  let X := (range n).filter fun i => f i ∈ A
  have sx : X ⊆ range n := filter_subset ..
  have eq : X.image f = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub ha)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
  refine ⟨X,⟨sx,?_,?_⟩,eq⟩
  · rw [← card_image_of_injOn (inj_on hf sx),eq]; exact size
  · intro r m
    apply (image_hit hf sx).mp
    rw [eq]
    exact hit _ (List.mem_map.mpr ⟨r,m,rfl⟩)

theorem encode (hf : Label w.n f) (live : Live w X) :
    X.image f ∈ family ((range w.n).image f) w.d (rowsAt w.n f w.rows) := by
  refine (family_iff ..).mpr ⟨image_mono f live.1,?_,?_⟩
  · rw [card_image_of_injOn (inj_on hf live.1),live.2.1]
  · intro q m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact (image_hit hf live.1).mpr (live.2.2 _ hr)

theorem apply_bad (bad : Bad w) (hf : Label w.n f) :
    ¬ feasible ((range w.n).image f) w.d w.h (rowsAt w.n f w.rows) := by
  rintro ⟨s,ht,ok⟩
  exact bad f hf s ht (fun _ h => ok _ (encode hf h))

def OnSide (w : State) (q : ℕ) (b : Bool) (f : ℕ → Fin u) (s : Strategy u) :=
  ∀ X, Live w X → (Hit X q ↔ b = true) → s.result (X.image f) = X.image f

theorem pool_bits (n : ℕ) (f : ℕ → Fin u) (Q : Items u) :
    ∃ q : ℕ, ∀ i < n, q.testBit i = true ↔ f i ∈ Q := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(q % 2^n) ||| (if f n ∈ Q then 2^n else 0),?_⟩
    intro i i1
    by_cases e : n = i
    · subst i
      by_cases m : f n ∈ Q <;> simp [m,Nat.testBit_mod_two_pow]
    have h : i < n := by omega
    by_cases m : f n ∈ Q <;> simp [m,Nat.testBit_mod_two_pow,e,h,hq i h]

theorem branch (s : Strategy u) (ok : Correct w f s) (ht : s.height ≤ w.h)
    (pos : 0 < w.h) :
    ∃ (q : ℕ) (l r : Strategy u), l.height ≤ w.h-1 ∧ r.height ≤ w.h-1 ∧
      OnSide w q false f l ∧ OnSide w q true f r := by
  cases s with
  | leaf a =>
    exact ⟨0,leaf a,leaf a,by simp [height],by simp [height],
      fun X m _ => ok X m, fun X m _ => ok X m⟩
  | test Q l r =>
    obtain ⟨q,hq⟩ := pool_bits w.n f Q
    have eq (X : Points) (m : Live w X) : ¬Disjoint (X.image f) Q ↔ Hit X q := by
      rw [not_disjoint_iff]
      constructor
      · rintro ⟨a,ha,b⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        exact ⟨i,hi,(hq i (mem_range.mp (m.1 hi))).mpr b⟩
      · rintro ⟨i,hi,b⟩
        exact ⟨f i,mem_image_of_mem f hi,(hq i (mem_range.mp (m.1 hi))).mp b⟩
    rw [height] at ht
    refine ⟨q,l,r,by omega,by omega,?_,?_⟩
    · intro X m miss
      have off := not_not.mp (fun h => Bool.false_ne_true (miss.mp ((eq X m).mp h)))
      simpa only [result,if_pos off] using ok X m
    · intro X m hit
      simpa only [result,if_neg ((eq X m).mpr (hit.mpr rfl))] using ok X m
end GroupCutoff.Strategy.Sparse
