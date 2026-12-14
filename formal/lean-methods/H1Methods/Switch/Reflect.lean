import H1Methods.Switch.Fragment

namespace Switch.Fragment
open Equiv Switch.Repair Switch.Amplify Switch.Presentation Switch.Seed PresentedGroup

variable {G H : Type} [Group G] [Group H]

theorem subgroup (f : G →* H) (hf : Function.Injective f) (hs : Sofic H) : Sofic G := by
  classical
  intro F hF η hη
  obtain ⟨A,fA,nA,dA,p,hp,hm,hn⟩ := hs (F.image f)
    (Finset.mem_image.mpr ⟨1,hF,map_one f⟩) η hη
  refine ⟨A,fA,nA,dA,p ∘ f,by simp [hp],?_,?_⟩
  · intro g hg h hh hgh
    simp only [Function.comp_apply,map_mul]
    exact hm _ (Finset.mem_image_of_mem f hg) _ (Finset.mem_image_of_mem f hh)
      (Finset.mem_image.mpr ⟨_,hgh,map_mul f _ _⟩)
  · intro g hg h
    exact hn _ (Finset.mem_image_of_mem f hg) (fun he => h (hf (he.trans (map_one f).symm)))

variable [DecidableEq G] (F : Finset G)

theorem table_identity (g h : G) (hg : g ∈ F) (hh : h ∈ F) (hp : g*h ∈ F) :
    let v := extend F (of : Mark F → PresentedGroup (laws F))
    v g * v h = v (g*h) := by
  have e : mk (laws F) (relation F (g,h)) = 1 := one_of_mem ⟨(g,h),⟨hg,hh,hp⟩,rfl⟩
  have hmk : mk (laws F) = FreeGroup.lift (of : Mark F → PresentedGroup (laws F)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]; rfl
  rw [hmk] at e
  simp only [relation,map_mul,map_inv,ext_word,mul_inv_eq_one] at e
  exact e

/-- The extracted presentation itself is non-sofic. This does not require
a claim that its elements have a decidable word problem. -/
theorem laws_nonsofic {δ : ℝ} (hd : 0 < δ) (obs : Obstruction (laws F) δ) :
    ¬ Sofic (PresentedGroup (laws F)) := by
  classical
  intro hs
  let u := (of : Mark F → PresentedGroup (laws F))
  let v := extend F u
  let B := insert 1 (F.image v)
  have mem (g : G) (hg : g ∈ F) : v g ∈ B := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg)
  obtain ⟨A,fA,nA,dA,p,hp,hm,hn⟩ := hs B (Finset.mem_insert_self _ _) δ hd
  have e (g : G) : extend F (p ∘ u) g = p (v g) := by
    unfold v extend
    split <;> simp [hp]
  have close : ∀ r ∈ laws F, move (FreeGroup.lift (p ∘ u) r) < δ := by
    rintro _ ⟨⟨g,h⟩,⟨hg,hh,hgh⟩,rfl⟩
    have prod : v g * v h = v (g*h) := table_identity F g h hg hh hgh
    have hh' := hm _ (mem g hg) _ (mem h hh) (by rw [prod]; exact mem _ hgh)
    rw [prod,hamming_move] at hh'
    simp only [relation,map_mul,map_inv,ext_word,e]
    exact hh'
  obtain ⟨k,hk⟩ := obs A _ close
  have mem' : u k ∈ B := by
    simpa only [v,extend,dif_pos k.property] using mem _ k.property.1
  have ne : u k ≠ 1 := by
    intro eq
    have h := congrArg (toGroup (valid_laws F)) eq
    unfold u at h
    rw [toGroup.of,map_one] at h
    exact k.property.2 h
  exact (not_lt_of_ge hk) (hn _ mem' ne)

variable {ι : Type} {R : Set (FreeGroup (Option ι))} (J : Type)
theorem output_nonsofic {δ : ℝ} (hd : 0 < δ) (obs : Obstruction (laws F) δ)
    (h : Good R) (hs : Good (laws F)) : ¬ Sofic (Output R (laws F) true J) :=
  fun h' => laws_nonsofic F hd obs (subgroup _ (seed_injective J h hs) h')

end Switch.Fragment
