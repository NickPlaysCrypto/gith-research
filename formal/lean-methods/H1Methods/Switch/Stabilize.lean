import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-! A permutation witness for the joined presentation, without normal-form
arguments for amalgams or iterated HNN extensions. -/
namespace Switch.Stabilize

open Equiv

variable {G : Type*} [Group G]

theorem height (a : G) (ha : ¬IsOfFinOrder a) :
    ∃ r : G → ℤ, ∀ x, r (a*x) = r x + 1 := by
  let s := MulAction.orbitRel (Subgroup.zpowers a) G
  let q := Quotient.mk s
  have hx (x : G) : ∃ k : ℤ, a ^ k * (q x).out = x := by
    have hr : s x (q x).out := Quotient.exact (q x).out_eq.symm
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
    exact ⟨k,by rw [hk]; exact hg⟩
  choose r hr using hx
  refine ⟨r, fun x => ?_⟩
  have he : q (a*x) = q x := Quotient.sound (show s (a*x) x from
    MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨a,Subgroup.mem_zpowers a⟩,rfl⟩))
  apply injective_zpow_iff_not_isOfFinOrder.mpr ha
  apply mul_right_cancel (b := (q x).out)
  have e := hr (a*x)
  rw [he] at e
  change a ^ r (a*x) * _ = a ^ (r x + 1) * _
  rw [e,add_comm,zpow_add,zpow_one,mul_assoc,hr]

def regular (G : Type*) [Group G] : G →* Perm (G × ℤ) where
  toFun a := { toFun := fun p => (a*p.1,p.2)
               invFun := fun p => (a⁻¹*p.1,p.2)
               left_inv := by intro p; simp
               right_inv := by intro p; simp }
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

theorem regular_injective : Function.Injective (regular G) := by
  intro x y h
  have := congrArg (fun g : Perm (G × ℤ) => (g (1,0)).1) h
  simpa [regular] using this

def straighten (a : G) (r : G → ℤ) : Perm (G × ℤ) where
  toFun p := (a ^ (-(p.2+r p.1)) * p.1,p.2+r p.1)
  invFun p := (a ^ p.2 * p.1,p.2-r (a ^ p.2 * p.1))
  left_inv := by intro p; simp only [zpow_neg, mul_inv_cancel_left,add_sub_cancel_right,Prod.mk.eta]
  right_inv := by intro p; simp [zpow_neg]

def shift (G : Type*) : Perm (G × ℤ) where
  toFun p := (p.1,p.2+1)
  invFun p := (p.1,p.2-1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem shift_eq (a : G) (r : G → ℤ) (hr : ∀ x, r (a*x) = r x + 1) :
    straighten a r * regular G a = shift G * straighten a r := by
  apply Perm.ext
  rintro ⟨x,n⟩
  change (a^(-(n+r (a*x)))*(a*x),n+r (a*x)) =
    (a^(-(n+r x))*x,n+r x+1)
  rw [hr,← add_assoc,← mul_assoc,← zpow_add_one,show -(n+r x+1)+1= -(n+r x) by omega]

theorem simultaneous (a b : G) (ha : ¬IsOfFinOrder a) (hb : ¬IsOfFinOrder b) :
    ∃ t : Perm (G × ℤ), t⁻¹ * regular G a * t = regular G b := by
  obtain ⟨r,hr⟩ := height a ha
  obtain ⟨s,hs⟩ := height b hb
  have X := shift_eq a r hr
  have Y := shift_eq b s hs
  refine ⟨(straighten a r)⁻¹ * straighten b s, ?_⟩
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, ← mul_assoc (straighten a r),
      X, mul_assoc, mul_inv_cancel_left, ← Y, inv_mul_cancel_left]
theorem infinite_map {H : Type*} [Group H] (i : G →* H) (hi : Function.Injective i)
    (a : G) (ha : ¬IsOfFinOrder a) : ¬IsOfFinOrder (i a) := by
  intro h
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  exact ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hi (by rw [map_pow,e,map_one])⟩)

variable {H : Type*} [Group H] {ι : Type*}

/-- Both input groups embed; the common generator agrees. The stable letters
are realized simultaneously in the same overgroup. -/
theorem join (a : G) (x : ι → G) (u b : H)
    (ha : ¬IsOfFinOrder a) (hx : ∀ i, ¬IsOfFinOrder (x i))
    (hu : ¬IsOfFinOrder u) (hb : ¬IsOfFinOrder b) :
    ∃ (f : G →* Perm ((G × H) × ℤ)) (g : H →* Perm ((G × H) × ℤ))
      (t : ι → Perm ((G × H) × ℤ)) (z : Perm ((G × H) × ℤ)),
      Function.Injective f ∧ Function.Injective g ∧ f a = g u ∧
      (∀ i, (t i)⁻¹ * f (x i) * t i = f a) ∧ z⁻¹ * f a * z = g b := by
  let l := MonoidHom.inl G H
  let r := MonoidHom.inr G H
  have il : Function.Injective l := fun _ _ he => congrArg Prod.fst he
  have ir : Function.Injective r := fun _ _ he => congrArg Prod.snd he
  obtain ⟨v,hv⟩ := simultaneous _ _ (infinite_map l il a ha) (infinite_map r ir u hu)
  obtain ⟨w,hw⟩ := simultaneous _ _ (infinite_map l il a ha) (infinite_map r ir b hb)
  choose t ht using fun i => simultaneous _ _ (infinite_map l il _ (hx i)) (infinite_map l il a ha)
  let f := (regular (G × H)).comp l
  let g := (MulAut.conj v).toMonoidHom.comp ((regular (G × H)).comp r)
  refine ⟨f,g,t,w*v⁻¹,regular_injective.comp il,
    (MulAut.conj v).injective.comp (regular_injective.comp ir),?_,ht,?_⟩
  · change regular _ (l a) = v * regular _ (r u) * v⁻¹
    rw [← hv]; group
  · change (w*v⁻¹)⁻¹ * regular _ (l a) * (w*v⁻¹) = v * regular _ (r b) * v⁻¹
    rw [← hw]; group

end Switch.Stabilize
