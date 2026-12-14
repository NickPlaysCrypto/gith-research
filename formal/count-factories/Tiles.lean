import Fast

/-! A disjoint cover records exact uniqueness, even when the ambient type is infinite. -/
noncomputable section
namespace CountTiles
open scoped Classical
open Finset CountLaw

variable {X Y I J H L : Type} {P Q : Set X → Prop} {s t : Set X}

def Cover (P : Set X → Prop) (s : Set X) :=
  ∃ (H : Type) (_ : Fintype H) (C : H → Set X),
    (∀ i, P (C i)) ∧ (∀ x, x ∈ s ↔ ∃ i, x ∈ C i) ∧
    ∀ i j x, x ∈ C i → x ∈ C j → i = j

theorem single (h : P s) : Cover P s :=
  ⟨Unit, inferInstance, fun _ => s, fun _ => h, by simp, by simp⟩

theorem empty : Cover P ∅ :=
  ⟨Empty, inferInstance, Empty.elim, by simp, by simp, by simp⟩

theorem append (hs : Cover P s) (ht : Cover P t) (hd : Disjoint s t) :
    Cover P (s ∪ t) := by
  obtain ⟨A,_,C,hc,ec,uc⟩ := hs
  obtain ⟨B,_,D,hb,eb,ub⟩ := ht
  refine ⟨A ⊕ B,inferInstance,Sum.elim C D, ?_, ?_, ?_⟩
  · rintro (a|b)
    · exact hc a
    · exact hb b
  · intro x
    simp [ec x, eb x, Sum.exists]
  · rintro (a|b) (a'|b') x hx hy
    · exact congrArg _ (uc a a' x hx hy)
    · exact (Set.disjoint_left.mp hd ((ec x).2 ⟨a,hx⟩) ((eb x).2 ⟨b',hy⟩)).elim
    · exact (Set.disjoint_left.mp hd ((ec x).2 ⟨a',hy⟩) ((eb x).2 ⟨b,hx⟩)).elim
    · exact congrArg _ (ub b b' x hx hy)

theorem refineCover (hs : Cover P s) (f : ∀ t, P t → t ⊆ s → Cover Q t) : Cover Q s := by
  obtain ⟨A,_,C,hc,ec,uc⟩ := hs
  choose B b D hb using fun a => f _ (hc a) (fun x hx => (ec x).2 ⟨a,hx⟩)
  let _ := b
  refine ⟨Σ a, B a, inferInstance, fun y => D y.1 y.2, fun y => (hb y.1).1 y.2, ?_, ?_⟩
  · intro x
    rw [ec]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := ((hb i).2.1 x).mp hi
      exact ⟨⟨i,j⟩,hj⟩
    · rintro ⟨⟨i,j⟩,hj⟩
      exact ⟨i,((hb i).2.1 x).mpr ⟨j,hj⟩⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ x hi hk
    have e := uc i k x (((hb i).2.1 x).mpr ⟨j,hi⟩) (((hb k).2.1 x).mpr ⟨l,hk⟩)
    subst k
    exact congrArg (Sigma.mk i) ((hb i).2.2 j l x hi hk)

theorem transport (hs : Cover P s) (f : X → Y) (hf : Set.InjOn f s)
    {R : Set Y → Prop} (h : ∀ t, P t → t ⊆ s → R (f '' t)) : Cover R (f '' s) := by
  obtain ⟨A,_,C,hc,ec,uc⟩ := hs
  have sub (i : A) : C i ⊆ s := fun x hx => (ec x).2 ⟨i,hx⟩
  refine ⟨A,inferInstance,fun i => f '' C i, fun i => h _ (hc i) (sub i), ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := (ec x).1 hx
      exact ⟨i,x,hi,rfl⟩
    · rintro ⟨i,x,hx,rfl⟩
      exact ⟨x,sub i hx,rfl⟩
  · rintro i j _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact uc i j x hx (hf (sub j hy) (sub i hx) e ▸ hy)

def grid (u : I → ℕ) (v : J → I → ℕ) [Fintype J] (r : J → ℕ) :=
  u + ∑ j, r j • v j

def Tile (s : Set (I → ℕ)) :=
  ∃ (J : Type) (_ : Fintype J) (u : I → ℕ) (v : J → I → ℕ),
    Function.Injective (grid u v) ∧ s = Set.range (grid u v)

theorem point (u : I → ℕ) : Tile {u} := by
  refine ⟨Empty,inferInstance,u,Empty.elim, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  ext x
  simp [Set.mem_range, grid, eq_comm]

theorem imageTile {s : Set (I → ℕ)} (hs : Cover Tile s)
    (f : (I → ℕ) →+ (J → ℕ)) (a : J → ℕ) (hf : Set.InjOn f s) :
    Cover Tile ((fun x => a + f x) '' s) := by
  refine transport hs _ (fun x hx y hy h => hf hx hy (add_left_cancel h)) ?_
  rintro _ ⟨K,_,u,v,hi,rfl⟩ hsub
  have eq : grid (a+f u) (f ∘ v) = (fun x => a + f x) ∘ grid u v := by
    funext r
    simp only [grid, Function.comp_apply, map_add, map_sum, map_nsmul, add_assoc]
  refine ⟨K,inferInstance,a+f u,f ∘ v, ?_, ?_⟩
  · rw [eq]
    exact fun r t h => hi (hf (hsub (Set.mem_range_self r)) (hsub (Set.mem_range_self t))
      (add_left_cancel h))
  · rw [eq, Set.range_comp]

theorem gridLinear [Fintype J] (u : I → ℕ) (v : J → I → ℕ)
    (hi : Function.Injective (grid u v)) : LinearIndependent ℕ v := by
  rw [Fintype.linearIndependent_iffₛ]
  exact fun f g h => congrFun (hi (show grid u v f = grid u v g by rw [grid, grid, h]))

theorem asPeriods {s : Set (I → ℕ)} (hs : Tile s) :
    ∃ (u : I → ℕ) (T : Finset (I → ℕ)), (∀ v ∈ T, v ≠ 0) ∧
    Function.Injective (expand u T) ∧ s = Set.range (expand u T) := by
  obtain ⟨J,_,u,v,hi,rfl⟩ := hs
  have h := gridLinear u v hi
  let T := univ.image v
  let e : J ≃ T := Equiv.ofBijective (fun j => ⟨v j,mem_image_of_mem v (mem_univ j)⟩)
    ⟨fun _ _ he => h.injective (congrArg Subtype.val he), by
      rintro ⟨w,hw⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact ⟨i,rfl⟩⟩
  let E := e.arrowCongr (Equiv.refl ℕ)
  have eq : grid u v = expand u T ∘ E := by
    funext r i
    simp only [grid, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, expand]
    congr 1
    apply Fintype.sum_equiv e
    intro j
    have ee : E r (e j) = r j := by simp [E]
    rw [ee]
    rfl
  refine ⟨u,T, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact h.ne_zero j
  · rw [eq] at hi
    intro f g
    obtain ⟨r,rfl⟩ := E.surjective f
    obtain ⟨t,rfl⟩ := E.surjective g
    exact fun e' => congrArg E (hi e')
  · rw [eq, Set.range_comp, E.surjective.range_eq, Set.image_univ]

def Encoded (a : (I → ℕ) → L) :=
  ∃ (H : Type) (_ : Fintype H) (u : H → I → ℕ) (T : H → Finset (I → ℕ)) (j : H → L),
    (∀ h v, v ∈ T h → v ≠ 0) ∧ Function.Bijective (code u T) ∧
    ∀ h r, a (expand (u h) (T h) r) = j h

theorem encode [Fintype L] (a : (I → ℕ) → L)
    (ha : ∀ l, Cover Tile {x | a x = l}) : Encoded a := by
  choose K k C hc using ha
  let _ := k
  let A := Σ l, K l
  let D := fun y : A => C y.1 y.2
  choose u T h using fun y : A => asPeriods ((hc y.1).1 y.2)
  have hu (y : A) (r : T y → ℕ) : expand (u y) (T y) r ∈ D y := by
    unfold D
    rw [(h y).2.2]
    exact Set.mem_range_self r
  have lab (y : A) (x : I → ℕ) (hx : x ∈ D y) : a x = y.1 :=
    ((hc y.1).2.1 x).2 ⟨y.2,hx⟩
  refine ⟨A,inferInstance,u,T,Sigma.fst,fun y => (h y).1, ⟨?_,?_⟩,fun y r => lab y _ (hu y r)⟩
  · rintro ⟨⟨l,i⟩,r⟩ ⟨⟨l',i'⟩,r'⟩ e
    change expand (u ⟨l,i⟩) _ r = expand (u ⟨l',i'⟩) _ r' at e
    have eq : l = l' := (lab ⟨l,i⟩ _ (hu _ r)).symm.trans (lab ⟨l',i'⟩ _ (e.symm ▸ hu _ r'))
    subst l'
    have eq' := (hc l).2.2 i i' _ (hu ⟨l,i⟩ r) (e.symm ▸ hu ⟨l,i'⟩ r')
    subst i'
    exact congrArg (Sigma.mk _) ((h _).2.1 e)
  · intro x
    obtain ⟨i,hi⟩ := ((hc (a x)).2.1 x).1 rfl
    rw [(h ⟨a x,i⟩).2.2] at hi
    obtain ⟨r,hr⟩ := hi
    exact ⟨⟨⟨a x,i⟩,r⟩,hr⟩

end CountTiles
