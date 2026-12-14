import Mathlib.GroupTheory.HNNExtension

/-!
# The two outer letters of a Higman chain generate a free subgroup

Use the HNN extension of an infinite cyclic group over the two trivial
subgroups as a model for the free group of rank two. Britton's lemma shows
that its natural map into a second doubling extension is injective.
-/

namespace Switch.HigmanPair

open HNNExtension HNNExtension.NormalWord Multiplicative

abbrev Z := Multiplicative ℤ

def e : Z := ofAdd 1

theorem e_ne_one : e ≠ 1 := fun h => (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg toAdd h)

abbrev Pair := HNNExtension Z ⊥ ⊥ (MulEquiv.refl _)

def X : Pair := t

def Y : Pair := of e

variable {G : Type} [Group G]

/-- Map the free pair by assigning the base cyclic group and the stable letter. -/
def pairMap (i : Z →* G) (s : G) : Pair →* G :=
  HNNExtension.lift (φ := MulEquiv.refl (⊥ : Subgroup Z)) i s (by
    intro a
    have ha : (a : Z) = 1 := Subgroup.mem_bot.mp a.property
    simp [ha])

@[simp] theorem pairMap_X (i : Z →* G) (s : G) : pairMap i s X = s :=
  HNNExtension.lift_t _ _ _

@[simp] theorem pairMap_of (i : Z →* G) (s : G) (z : Z) :
    pairMap i s (of z) = i z := HNNExtension.lift_of _ _ _ _

/-- Exchange the two generators. -/
def flip : Pair →* Pair := pairMap (zpowersHom Pair X) Y

@[simp] theorem flip_X : flip X = Y := pairMap_X _ _

@[simp] theorem flip_Y : flip Y = X := by
  simp [flip, Y, zpowersHom_apply, e]

theorem flip_injective : Function.Injective flip := by
  have hh : flip.comp flip = MonoidHom.id Pair := by
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext_mint
      change flip (flip Y) = Y
      rw [flip_Y, flip_X]
    · change flip (flip X) = X
      rw [flip_X, flip_Y]
  exact Function.LeftInverse.injective (f := flip) (g := flip) fun x => DFunLike.congr_fun hh x

variable {A B : Subgroup G}

/-- Every free-pair word stays reduced if the base cyclic group meets
the two associated subgroups only in the identity. -/
def pushWord (i : Z →* G)
    (h : ∀ (u : ℤˣ) (z : Z), i z ∈ toSubgroup A B u → z = 1)
    (w : ReducedWord Z ⊥ ⊥) : ReducedWord G A B where
  head := i w.head
  toList := w.toList.map (fun x => (x.1, i x.2))
  chain := List.isChain_map_of_isChain _ (by
    intro a b hab hm
    apply hab
    have he : a.2 = 1 := h a.1 a.2 hm
    rw [he]
    exact Subgroup.one_mem _) w.chain

theorem pushWord_prod (φ : A ≃* B) (i : Z →* G)
    (h : ∀ (u : ℤˣ) (z : Z), i z ∈ toSubgroup A B u → z = 1)
    (w : ReducedWord Z ⊥ ⊥) :
    (pushWord i h w).prod φ =
      pairMap (of.comp i) (t : HNNExtension G A B φ) (w.prod (MulEquiv.refl _)) := by
  simp only [ReducedWord.prod, pushWord, map_mul, map_list_prod, List.map_map,
    Function.comp_def, map_zpow, pairMap_of, MonoidHom.comp_apply]
  rfl

theorem pairMap_injective (φ : A ≃* B) (i : Z →* G) (hi : Function.Injective i)
    (h : ∀ (u : ℤˣ) (z : Z), i z ∈ toSubgroup A B u → z = 1) :
    Function.Injective (pairMap (of.comp i) (t : HNNExtension G A B φ)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨d⟩ := TransversalPair.nonempty Z ⊥ ⊥
  obtain ⟨w, hw⟩ := (NormalWord.equiv (MulEquiv.refl _) d).symm.surjective x
  change w.toReducedWord.prod (MulEquiv.refl _) = x at hw
  rw [← hw, ← pushWord_prod φ i h] at hx
  have hempty := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ
    (pushWord i h w.toReducedWord) (by rw [hx]; exact Subgroup.one_mem _)
  have hl : w.toList = [] := List.map_eq_nil_iff.mp hempty
  simp only [ReducedWord.prod, pushWord, hl, List.map_nil, List.prod_nil, mul_one] at hx
  have head : w.head = 1 := hi ((of_injective φ) (hx.trans (map_one _).symm) |>.trans
    (map_one i).symm)
  rw [← hw]
  simp only [ReducedWord.prod, hl, head, map_one, List.map_nil, List.prod_nil, mul_one]

/-! ## Doubling a cyclic subgroup -/

def twice : Z →* Z := powMonoidHom 2

theorem twice_injective : Function.Injective twice := by
  intro x y h
  simp only [twice, powMonoidHom_apply, pow_two] at h
  have hh := congrArg toAdd h
  change x.toAdd + x.toAdd = y.toAdd + y.toAdd at hh
  apply toAdd.injective
  omega

variable (i : Z →* G) (hi : Function.Injective i)

/-- Identify the cyclic image of `i` with its subgroup of squares. -/
noncomputable def squareEquiv : i.range ≃* (i.comp twice).range :=
  (MonoidHom.ofInjective hi).symm.trans
    (MonoidHom.ofInjective (f := i.comp twice) (hi.comp twice_injective))

abbrev Step := HNNExtension G i.range (i.comp twice).range (squareEquiv i hi)

theorem squareEquiv_apply (z : Z) :
    (squareEquiv i hi (MonoidHom.ofInjective hi z) : G) = i z * i z := by
  rw [squareEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MonoidHom.ofInjective_apply, MonoidHom.comp_apply, twice, powMonoidHom_apply,
    pow_two, map_mul]

theorem double_conj (z : Z) :
    (t : Step i hi) * of (i z) * t⁻¹ = of (i z) * of (i z) := by
  have h := HNNExtension.equiv_eq_conj (φ := squareEquiv i hi) (MonoidHom.ofInjective hi z)
  rw [squareEquiv_apply, MonoidHom.ofInjective_apply, map_mul] at h
  exact h.symm

/-- Exponent sum in the new letter. -/
noncomputable def height : Step i hi →* Z := HNNExtension.lift 1 e (by simp)

@[simp] theorem height_of (g : G) : height i hi (of g) = 1 := by
  rw [height, lift_of, MonoidHom.one_apply]

@[simp] theorem height_t : height i hi t = e := HNNExtension.lift_t _ _ _

theorem t_ne_one : (t : Step i hi) ≠ 1 := by
  intro ht
  exact e_ne_one ((height_t i hi).symm.trans ((congrArg (height i hi) ht).trans (map_one _)))

/-- The first extension supplies two independent infinite cyclic subgroups. -/
theorem exists_first :
    ∃ (K : Type) (_ : Group K) (j k : Z →* K),
      Function.Injective j ∧ Function.Injective k ∧
      k e * j e * (k e)⁻¹ = j e * j e ∧ (∀ z, j z ∈ k.range → z = 1) := by
  let m := MonoidHom.id Z
  have hm : Function.Injective m := Function.injective_id
  let j : Z →* Step m hm := HNNExtension.of
  let k : Z →* Step m hm := zpowersHom _ t
  have hk : k e = t := by simp [k, e, zpowersHom_apply]
  have hj : Function.Injective j := HNNExtension.of_injective _
  have hr : (height m hm).comp k = MonoidHom.id Z := by
    apply MonoidHom.ext_mint
    change height m hm (k e) = e
    rw [hk, height_t]
  have hret (z : Z) : height m hm (k z) = z := DFunLike.congr_fun hr z
  refine ⟨Step m hm, inferInstance, j, k, hj,
    Function.LeftInverse.injective (g := height m hm) hret, ?_, ?_⟩
  · rw [hk]
    exact double_conj m hm e
  · rintro z ⟨w, hw⟩
    have hw1 : w = 1 := by
      rw [← hret w, hw]
      exact height_of m hm z
    rw [hw1, map_one] at hw
    exact hj (hw.symm.trans (map_one j).symm)

/-- The outer generators of a two-step Higman chain can be identified
injectively with the same two generators in either order. -/
theorem exists_pair :
    ∃ (G S : Type) (_ : Group G) (_ : Group S) (a b c : G) (x z : S)
      (u v : S →* G),
      a * b * a⁻¹ = b * b ∧ b * c * b⁻¹ = c * c ∧ a ≠ 1 ∧
      Function.Injective u ∧ Function.Injective v ∧
      u x = a ∧ u z = c ∧ v x = c ∧ v z = a := by
  obtain ⟨K, gK, j, k, hj, hk, hbc, hdisj⟩ := exists_first
  let incl : K →* Step k hk := HNNExtension.of
  let u := pairMap (incl.comp j) (t : Step k hk)
  have hu : Function.Injective u := by
    apply pairMap_injective (squareEquiv k hk) j hj
    intro sign z hz
    apply hdisj
    unfold toSubgroup at hz
    split at hz
    · exact hz
    · obtain ⟨w, hw⟩ := hz
      exact ⟨twice w, hw⟩
  have hX : u X = t := pairMap_X _ _
  have hY : u Y = incl (j e) := pairMap_of _ _ _
  refine ⟨Step k hk, Pair, inferInstance, inferInstance, t, incl (k e), incl (j e),
    X, Y, u, u.comp flip, double_conj k hk e, ?_, t_ne_one k hk, hu,
    hu.comp flip_injective, hX, hY, ?_, ?_⟩
  · simpa only [map_mul, map_inv] using congrArg incl hbc
  · rw [MonoidHom.comp_apply, flip_X, hY]
  · rw [MonoidHom.comp_apply, flip_Y, hX]

end Switch.HigmanPair
