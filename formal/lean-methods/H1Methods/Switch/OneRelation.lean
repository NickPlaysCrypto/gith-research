import H1Methods.Switch.StableGap

/-! A fixed presentation with one variable relation. Replace a generator uᵢ
by Xᵢ s⁻¹ so that the new generators always project nontrivially to ℤ. Only
the marked generator y tests the original word. -/
noncomputable section
namespace Switch.OneRelation
open Switch.Seed Switch.Presentation Switch.Fragment Switch.StableGap Switch.Repair
open Switch.Reduction PresentedGroup

variable {X : Type}

abbrev Alphabet (X : Type) := Option (Option X)
def diff (i : X) : FreeGroup (Alphabet X) :=
  FreeGroup.of (some (some i)) * (FreeGroup.of (some none))⁻¹
def sub : FreeGroup X →* FreeGroup (Alphabet X) := FreeGroup.lift diff
def base (U : Set (FreeGroup X)) := sub '' U
def test (u : FreeGroup X) : FreeGroup (Alphabet X) := FreeGroup.of none * (sub u)⁻¹
def add (U : Set (FreeGroup X)) (u : FreeGroup X) := insert (test u) (base U)

theorem finite_add {U : Set (FreeGroup X)} (fin : U.Finite) (u : FreeGroup X) :
    (add U u).Finite := (fin.image sub).insert _

variable (U : Set (FreeGroup X)) (u : FreeGroup X)
abbrev B := PresentedGroup U
abbrev Z := Multiplicative ℤ
abbrev ambient (X : Type) (U : Set (FreeGroup X)) := B U × Z

def image (y : Z) : Alphabet X → ambient X U
  | none => (mk U u,y)
  | some none => (1,Multiplicative.ofAdd 1)
  | some (some i) => (of i,Multiplicative.ofAdd 1)

theorem eval_sub (y : Z) (w : FreeGroup X) :
    FreeGroup.lift (image U u y) (sub w) = (mk U w,(1 : Z)) := by
  have e : (FreeGroup.lift (image U u y)).comp sub =
      (MonoidHom.inl (B U) Z).comp (mk U) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,sub,FreeGroup.lift_apply_of,diff,map_mul,map_inv,image]
    ext <;> simp [of]
  exact DFunLike.congr_fun e w

theorem base_ok (y : Z) : ∀ w ∈ base U, FreeGroup.lift (image U u y) w = 1 := by
  rintro _ ⟨r,h,rfl⟩
  rw [eval_sub,one_of_mem h]; rfl

theorem add_ok : ∀ w ∈ add U u, FreeGroup.lift (image U u 1) w = 1 := by
  rintro w (he|h)
  · rw [he,test,map_mul,map_inv,FreeGroup.lift_apply_of,eval_sub,image,mul_inv_cancel]
  · exact base_ok _ _ _ _ h

theorem infinite_snd (v : ambient X U) (h : v.2 = Multiplicative.ofAdd 1) :
    ¬IsOfFinOrder v := by
  intro he
  obtain ⟨k,hk,hv⟩ := he.exists_pow_eq_one
  have eq : v.2 ^ k = 1 := congrArg Prod.snd hv
  have t := (isOfFinOrder_iff_eq_one v.2).mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hk,eq⟩)
  exact one_ne_zero (α:=ℤ) (congrArg Multiplicative.toAdd (h.symm.trans t))

theorem pull_infinite {T A : Type} [Group T] [Group A] (φ : A →* T)
    (x : A) (h : ¬IsOfFinOrder (φ x)) : ¬IsOfFinOrder x := by
  intro hx
  obtain ⟨k,hk,he⟩ := hx.exists_pow_eq_one
  exact h (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k,hk,by rw [← map_pow,he,map_one]⟩)

theorem base_good : Good (base U) := by
  intro i
  apply pull_infinite (toGroup (base_ok U 1 (Multiplicative.ofAdd 1)))
  rw [toGroup.of]
  apply infinite_snd
  rcases i with (_|(_|i)) <;> rfl

theorem add_good (hi : ¬IsOfFinOrder (mk U u)) : Good (add U u) := by
  intro i
  apply pull_infinite (toGroup (add_ok U u))
  rw [toGroup.of]
  rcases i with (_|(_|i))
  · exact pull_infinite (MonoidHom.fst _ _) _ hi
  · exact infinite_snd _ _ rfl
  · exact infinite_snd _ _ rfl

/-- An embedded copy of the entire original group, even when it has torsion. -/
theorem embedding : ∃ f : B U →* PresentedGroup (base U), Function.Injective f := by
  let q := mk (base U)
  have good : ∀ r ∈ U, FreeGroup.lift (q ∘ diff) r = 1 := by
    have e : FreeGroup.lift (q ∘ diff) = q.comp sub := by
      apply FreeGroup.ext_hom; intro i; simp [sub]
    intro r hr
    rw [e,MonoidHom.comp_apply]
    exact one_of_mem ⟨r,hr,rfl⟩
  let f := toGroup good
  let p := (MonoidHom.fst _ _).comp (toGroup (base_ok U 1 1))
  have he : p.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change p (toGroup good (of i)) = _
    rw [toGroup.of]
    change p ((of (some (some i))) * (of (some none))⁻¹) = _
    simp [p,image]
  refine ⟨f, fun x y h => ?_⟩
  change MonoidHom.id _ x = MonoidHom.id _ y
  rw [← he]
  change p (f x) = p (f y)
  rw [h]

theorem kills (h : mk U u = 1) : (of none : PresentedGroup (add U u)) = 1 := by
  let q := mk (add U u)
  have e : FreeGroup.lift (q ∘ diff) = q.comp sub := by
    apply FreeGroup.ext_hom; intro i; simp [sub]
  have good : ∀ r ∈ U, FreeGroup.lift (q ∘ diff) r = 1 := by
    intro r hr
    rw [e,MonoidHom.comp_apply]
    exact one_of_mem (Or.inr ⟨r,hr,rfl⟩)
  have ee : (toGroup good).comp (mk U) = q.comp sub := by
    rw [← e]
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact toGroup.of good
  have hu : q (sub u) = 1 := by
    change (q.comp sub) u = 1
    rw [← ee,MonoidHom.comp_apply,h,map_one]
  have hh : q (test u) = 1 := one_of_mem (Set.mem_insert _ _)
  rw [test,map_mul,map_inv,hu,inv_one,mul_one] at hh
  exact hh

variable {G : Type} [Group G] [DecidableEq G] {F : Finset G} {δ : ℝ}

theorem killed_output (F : Finset G) (J : Type) (h : mk U u = 1) :
    (of (Letter.x none) : Output (add U u) (laws F) true J) = 1 := by
  have he := congrArg ((inputMap _ true J).comp (fromLeft (add U u) (laws F))) (kills U u h)
  rw [MonoidHom.comp_apply,fromLeft_of,inputMap_of,map_one] at he
  exact he

theorem universal (J : Type) (hs : Good (laws F)) :
    ∃ φ : B U →* Output (base U) (laws F) true J, Function.Injective φ := by
  obtain ⟨f,hf⟩ := embedding U
  exact ⟨(inputMap _ true J).comp ((fromLeft (base U) (laws F)).comp f),
    (input_injective J (good_mix (base_good U) hs)).comp
      ((left_injective _ _).comp hf)⟩

def TF (U : Set (FreeGroup X)) : Prop := ∀ x : B U, x ≠ 1 → ¬IsOfFinOrder x

theorem sofic_iff (J : Type) (tf : TF U) (hs : Good (laws F))
    (hd : 0 < δ) (obs : Obstruction (laws F) δ) :
    Sofic (Output (add U u) (laws F) true J) ↔ mk U u = 1 :=
  ⟨fun ho => by
    by_contra h
    exact output_nonsofic F J hd obs (add_good U u (tf _ h)) hs ho,
    fun h => free_case (killed_output U u F J h)⟩

theorem iso_iff_word (J : Type) (tf : TF U) (hs : Good (laws F))
    (hd : 0 < δ) (obs : Obstruction (laws F) δ) :
    Nonempty (Output (add U u) (laws F) true J ≃* Output (add U u) (laws F) false J)
      ↔ mk U u = 1 := by
  constructor
  · rintro ⟨e⟩
    exact (sofic_iff U u J tf hs hd obs).mp
      (subgroup e.toMonoidHom e.injective (split_sofic _ _))
  · intro h
    exact iso_iff_killed.mpr (killed_output U u F J h)


/-- Literally one extra word in the final presentation, after all gadgets. -/
theorem one_extra (F : Finset G) (J : Type) (j : Bool) :
    rels (mix (add U u) (laws F)) j J =
      insert (FreeGroup.lift (FreeGroup.of ∘ Letter.x) (liftWord left (test u)))
        (rels (mix (base U) (laws F)) j J) := by
  have e : mix (add U u) (laws F) =
      insert (liftWord left (test u)) (mix (base U) (laws F)) := by
    simp only [mix,add,Set.image_insert_eq,Set.insert_union]
  rw [e]
  ext v
  constructor
  · intro h
    cases h with
    | input r hr =>
      rcases hr with h|h
      · rw [h]; exact Or.inl rfl
      · exact Or.inr (.input _ h)
    | ab => exact Or.inr .ab
    | bc => exact Or.inr .bc
    | cd => exact Or.inr .cd
    | da => exact Or.inr .da
    | link i => exact Or.inr (.link i)
    | one => exact Or.inr .one
    | two => exact Or.inr .two
  · rintro (h|h)
    · rw [h]; exact .input _ (Set.mem_insert _ _)
    cases h with
    | input r hr => exact .input _ (Or.inr hr)
    | ab => exact .ab
    | bc => exact .bc
    | cd => exact .cd
    | da => exact .da
    | link i => exact .link i
    | one => exact .one
    | two => exact .two

abbrev Word (X : Type) := List (X × Bool)
abbrev variant (F : Finset G) (j : Bool) (v : Word X) :=
  Output (add U (FreeGroup.mk v)) (laws F) j Empty

theorem letters_finite (ι J : Type) [Finite ι] [Finite J] : Finite (Letter ι J) := by
  let f : Option ι ⊕ ι ⊕ J ⊕ Fin 5 → Letter ι J
    | .inl i => .x i
    | .inr (.inl i) => .t i
    | .inr (.inr (.inl k)) => .extra k
    | .inr (.inr (.inr k)) => ![.b,.c,.d,.z,.w] k
  apply Finite.of_surjective f
  rintro (i|_|_|_|_|_|i|k)
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inr (.inr 0)),rfl⟩
  · exact ⟨.inr (.inr (.inr 1)),rfl⟩
  · exact ⟨.inr (.inr (.inr 2)),rfl⟩
  · exact ⟨.inr (.inr (.inr 3)),rfl⟩
  · exact ⟨.inr (.inr (.inr 4)),rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · exact ⟨.inr (.inr (.inl k)),rfl⟩

theorem relations_finite {ι : Type} [Finite ι] {R : Set (FreeGroup (Option ι))}
    (h : R.Finite) (j : Bool) (J : Type) : (rels R j J).Finite := by
  let O := (FreeGroup.of : Letter ι J → FreeGroup (Letter ι J))
  let a := O (.x none)
  let b := O .b
  let c := O .c
  let d := O .d
  let z := O .z
  let w := O .w
  let p := if j then z⁻¹ * a * z * b⁻¹ else z⁻¹ * a
  let q := if j then w * z⁻¹ else z * b⁻¹
  let link (i : ι) := (O (.t i))⁻¹ * O (.x (some i)) * O (.t i) * a⁻¹
  have fixed : ({double a b,double b c,double c d,double d a,p,q} : Set _).Finite := by
    exact (((((Set.finite_singleton q).insert p).insert _).insert _).insert _).insert _
  apply ((h.image (FreeGroup.lift (O ∘ Letter.x))).union
    ((Set.finite_range link).union fixed)).subset
  intro r hr
  cases hr with
  | input u hu => exact Or.inl ⟨u,hu,rfl⟩
  | link i => exact Or.inr (Or.inl ⟨i,rfl⟩)
  | _ => exact Or.inr (Or.inr (by simp [a,b,c,d,z,w,p,q,O]))

variable [Primcodable X] [Finite X]
/-- A single fixed base presentation and one varying relator. No promise on
the input word. Codes are standard signed words. -/
theorem one_relation_hardness (fin : U.Finite) (tf : TF U)
    (hard : ¬ ComputablePred (fun v : Word X => mk U (FreeGroup.mk v) = 1))
    (tfG : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) (ns : ¬Sofic G) :
    ∃ (F : Finset G) (C : ℝ), Finite (Mark F) ∧ (laws F).Finite ∧
      (base U).Finite ∧ Finite (Letter (Option X ⊕ Mark F) Empty) ∧
      (rels (mix (base U) (laws F)) true Empty).Finite ∧ Uniform F C ∧
      (∀ v, Sofic (variant U F true v) ↔ mk U (FreeGroup.mk v) = 1) ∧
      (¬ Solves (fun _ : Word X => True) (fun v (b : ℕ) => b = 0 ↔ Sofic (variant U F true v))) ∧
      (¬ Solves (fun _ : Word X => True) (fun v z => |decode z -
        Gap.distance (variant U F true v) (variant U F false v)| < 1/2)) ∧
      (∀ ε : ℝ, Solves (fun _ : Word X => True) (fun v z => |decode z -
        Gap.distance (variant U F true v) (variant U F false v)| ≤ ε) ↔ 1/2 ≤ ε) := by
  obtain ⟨F,δ,hfin,hs,hd,hd',obs⟩ := extract tfG ns
  have iffS (v : Word X) : Sofic (variant U F true v) ↔ mk U (FreeGroup.mk v) = 1 :=
    sofic_iff U _ Empty tf hs hd obs
  have r : Realizes (fun v : Word X => mk U (FreeGroup.mk v) = 1)
      (fun _ => True) (variant U F true) (variant U F false) :=
    ⟨id,Computable.id,fun _ => trivial,fun v => iso_iff_word U _ Empty tf hs hd obs⟩
  let _ := marks_finite F
  refine ⟨F,rate δ,marks_finite F,hfin,fin.image _,letters_finite _ _,
    relations_finite (finite_mix _ _ (fin.image _) hfin) _ _,uniform hd hd' obs,iffS,?_,
    no_approx r hard,closed_error_iff r hard⟩
  intro alg
  apply hard
  have ht : ComputablePred (fun b : ℕ => b = 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  exact computable_of_promised (Computable.id (α:=Word X)) (fun _ => trivial) ht
    (fun v _ hb => Iff.trans hb (iffS v)) alg

end Switch.OneRelation
