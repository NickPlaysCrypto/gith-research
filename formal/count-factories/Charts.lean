import Rays

/-! Closure under Boolean combinations of affine integrality tests. -/
noncomputable section
namespace CountCharts
open CountTiles CountRays Finset
open scoped Classical

variable {I J K : Type} {s t : Set (I → ℕ)}

def chart (s : Set (I → ℕ)) :=
  ∃ (J : Type) (_ : Fintype J) (Z : Set (J → ℕ)) (f : (J → ℕ) →+ (I → ℕ)),
    Flat Z ∧ Set.InjOn f Z ∧ s = f '' Z

def tests (s : Set (I → ℕ)) := Cover chart s ∧ Cover chart sᶜ

def fst (I J : Type) : (I ⊕ J → ℕ) →+ (I → ℕ) :=
  ⟨⟨fun x i => x (.inl i), rfl⟩,fun _ _ => rfl⟩

def snd (I J : Type) : (I ⊕ J → ℕ) →+ (J → ℕ) :=
  ⟨⟨fun x j => x (.inr j), rfl⟩,fun _ _ => rfl⟩

theorem tiled (h : Cover chart s) : Cover Tile s := by
  apply refineCover h
  rintro _ ⟨J,_,Z,f,flat,inj,rfl⟩ _
  simpa using imageTile (decompose flat) f 0 inj

theorem both (hs : chart s) (ht : chart t) : chart (s ∩ t) := by
  obtain ⟨A,_,X,f,hx,ix,rfl⟩ := hs
  obtain ⟨B,_,Y,g,hy,iy,rfl⟩ := ht
  let l := fst A B
  let r := snd A B
  let Z := {z | l z ∈ X ∧ r z ∈ Y ∧ f (l z) = g (r z)}
  refine ⟨A ⊕ B,inferInstance,Z,f.comp l,?_,?_,?_⟩
  · rintro a ⟨ha,ha',ea⟩ b ⟨hb,hb',eb⟩ c ⟨hc,hc',ec⟩ d e
    have e1 := congrArg l e
    have e2 := congrArg r e
    simp only [map_add] at e1 e2
    refine ⟨hx _ ha _ hb _ hc _ e1,hy _ ha' _ hb' _ hc' _ e2,?_⟩
    apply add_left_cancel (a := f (l a))
    rw [← map_add, e1, map_add, eb, ec, ea, ← map_add, ← e2, map_add]
  · rintro x ⟨hx,hx',ex⟩ y ⟨hy,hy',ey⟩ e
    have e1 := ix hx hy e
    have e2 := iy hx' hy' (ex.symm.trans ((congrArg f e1).trans ey))
    funext k
    cases k with
    | inl i => exact congrFun e1 i
    | inr i => exact congrFun e2 i
  · ext x
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,⟨b,hb,e⟩⟩
      exact ⟨Sum.elim a b, ⟨ha,hb,e.symm⟩,rfl⟩
    · rintro ⟨z,⟨ha,hb,e⟩,rfl⟩
      exact ⟨⟨_,ha,rfl⟩,⟨_,hb,e.symm⟩⟩

theorem joint (hs : Cover chart s) (ht : Cover chart t) : Cover chart (s ∩ t) := by
  obtain ⟨A,_,C,hc,ec,uc⟩ := hs
  obtain ⟨B,_,D,hd,ed,ud⟩ := ht
  refine ⟨A × B,inferInstance,fun z => C z.1 ∩ D z.2,fun z => both (hc _) (hd _),?_,?_⟩
  · intro x
    simp only [Set.mem_inter_iff,ec,ed,Prod.exists]
    grind
  · rintro ⟨i,j⟩ ⟨k,l⟩ x ⟨hi,hj⟩ ⟨hk,hl⟩
    exact Prod.ext (uc i k x hi hk) (ud j l x hj hl)

theorem universal [Fintype I] : chart (Set.univ : Set (I → ℕ)) :=
  ⟨I,inferInstance,Set.univ,AddMonoidHom.id _, by simp [Flat],fun _ _ _ _ h => h,by simp⟩

theorem neg (h : tests s) : tests sᶜ := ⟨h.2,by simpa using h.1⟩

theorem union (hs : tests s) (ht : tests t) : tests (s ∪ t) := by
  constructor
  · rw [show s ∪ t = s ∪ (sᶜ ∩ t) by ext; simp; tauto]
    exact CountTiles.append hs.1 (joint hs.2 ht.1) (Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx))
  · rw [Set.compl_union]
    exact joint hs.2 ht.2

theorem inter (hs : tests s) (ht : tests t) : tests (s ∩ t) := by
  simpa using neg (union (neg hs) (neg ht))

theorem allOn [Fintype I] [Fintype J] {P : (I → ℕ) → J → Prop}
    (h : ∀ j, tests {x | P x j}) : tests {x | ∀ j, P x j} := by
  suffices aux : ∀ S : Finset J, tests {x | ∀ j ∈ S, P x j} by simpa using aux univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_implies, implies_true, Set.ofPred_true]
    exact ⟨single universal,by simpa using (CountTiles.empty (X := I → ℕ) (P := chart))⟩
  | @insert i S _ ih =>
    simpa [Set.ofPred_and] using inter (h i) ih

def Affine {R : Type} [Add R] (f : (I → ℕ) → R) :=
  ∀ a b c d, a+d = b+c → f a + f d = f b + f c

theorem equation [Fintype I] (f : (I → ℕ) → ℤ) (hf : Affine f) (m k : ℤ) (hm : m ≠ 0) :
    chart {x | ∃ n : ℕ, f x = m*n + k} := by
  let l := fst I Unit
  let r := snd I Unit
  let Z := {y | f (l y) = m * (r y () : ℤ) + k}
  refine ⟨I ⊕ Unit, inferInstance,Z,l,?_,?_,?_⟩
  · intro a ha b hb c hc d e
    have h1 := hf (l a) (l b) (l c) (l d) (by rw [← map_add, ← map_add, e])
    have h2 : (r a () : ℤ) + r d () = r b () + r c () := by
      exact_mod_cast congrFun (show r a + r d = r b + r c by rw [← map_add, ← map_add,e]) ()
    change f (l d) = m * (r d () : ℤ) + k
    simp only [Z,Set.mem_ofPred] at ha hb hc
    linear_combination h1 - ha + hb + hc - m*h2
  · intro a ha b hb e
    simp only [Z,Set.mem_ofPred] at ha hb
    have eq : r a () = r b () := by
      exact_mod_cast mul_left_cancel₀ hm (add_right_cancel (ha.symm.trans ((congrArg f e).trans hb)))
    funext i
    cases i with
    | inl i => exact congrFun e i
    | inr i => exact eq
  · ext x
    constructor
    · rintro ⟨n,h⟩
      exact ⟨Sum.elim x (fun _ => n), h, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨r y (),hy⟩

theorem progression [Fintype I] (f : (I → ℕ) → ℤ) (hf : Affine f) (m : ℕ) (hm : 0 < m) :
    tests {x | ∃ n : ℕ, f x = (m:ℤ)*n} := by
  let D := {x | ∃ n : ℕ, f x = (-1:ℤ) * n + (-1)}
  let R := fun i : Fin (m-1) => {x | ∃ n : ℕ, f x = (m:ℤ)*n + (i.val+1:ℤ)}
  have pm : (0:ℤ) < m := by exact_mod_cast hm
  have hD := single (equation f hf (-1) (-1) (by decide))
  have hR : Cover chart {x | ∃ i, x ∈ R i} := by
    refine ⟨Fin (m-1),inferInstance,R,fun i => equation f hf _ _ pm.ne', fun _ => Iff.rfl,?_⟩
    rintro i j x ⟨n,hn⟩ ⟨k,hk⟩
    have e (i : Fin (m-1)) (n : ℕ) :
        ((m:ℤ)*n + (i.val+1:ℤ)) % m = (i.val+1:ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
    have hh := congrArg (fun z : ℤ => z % m) (hn.symm.trans hk)
    change ((m:ℤ)*n + (i.val+1:ℤ)) % m = ((m:ℤ)*k + (j.val+1:ℤ)) % m at hh
    rw [e,e] at hh
    exact Fin.ext (by omega)
  refine ⟨by simpa using single (equation f hf _ 0 pm.ne'), ?_⟩
  have eq : {x | ∃ n : ℕ, f x = (m:ℤ)*n}ᶜ = D ∪ {x | ∃ i, x ∈ R i} := by
    ext x
    change (¬ ∃ n : ℕ, f x = (m:ℤ)*n) ↔ _
    constructor
    · intro h
      by_cases hn : f x < 0
      · exact Or.inl ⟨(-1-f x).toNat,by omega⟩
      have hd := Int.ediv_nonneg (not_lt.mp hn) pm.le
      have hr := Int.emod_nonneg (f x) pm.ne'
      have hl := Int.emod_lt_of_pos (f x) pm
      have hdv := Int.emod_add_mul_ediv (f x) m
      have he : f x = (m:ℤ) * (↑(f x / m).toNat : ℤ) + f x % m := by
        rw [Int.toNat_of_nonneg hd]; omega
      have ne : f x % m ≠ 0 := fun ez => h ⟨(f x / m).toNat,by simpa only [ez, add_zero] using he⟩
      refine Or.inr ⟨⟨(f x % m - 1).toNat,by omega⟩,(f x / m).toNat,?_⟩
      dsimp
      omega
    · rintro (⟨k,hk⟩|⟨i,k,hk⟩) ⟨n,hn⟩
      · have : 0 ≤ (m:ℤ)*n := by positivity
        omega
      · have hh := congrArg (fun z : ℤ => z % m) (hn.symm.trans hk)
        change ((m:ℤ)*n) % m = ((m:ℤ)*k + (i.val+1:ℤ)) % m at hh
        rw [Int.mul_emod_right, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] at hh <;> omega
  rw [eq]
  refine CountTiles.append hD hR (Set.disjoint_left.mpr ?_)
  rintro x ⟨n,hn⟩ ⟨i,k,hk⟩
  have : 0 ≤ (m:ℤ)*k := by positivity
  omega

end CountCharts
