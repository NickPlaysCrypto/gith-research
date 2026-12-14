import Charts

/-! Disjoint simple decomposition and exact sampling from Mathlib semilinearity.
The scalar-extension argument uses the positive/negative split also used in
Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic (Dexin Zhang, 2025). -/
noncomputable section
namespace CountSemilinear
open CountTiles CountCharts CountLaw CountFactory CountFast CountCaps
open Finset
open scoped Classical Pointwise

variable {I J L : Type} [Fintype I]

theorem denominator (f : (I → ℕ) → ℚ) (hf : Affine f) :
    ∃ m : ℕ, 0 < m ∧ ∀ x, ∃ z : ℤ, (z : ℚ) = m * f x := by
  obtain ⟨G,hG⟩ := AddMonoid.FG.fg_top (M := I → ℕ)
  let S := insert 0 G
  let m := ∏ x ∈ S, (f x).den
  have hp : 0 < m := prod_pos (fun x _ => Rat.den_pos _)
  have gen (x : I → ℕ) (hx : x ∈ S) : ∃ z : ℤ, (z : ℚ) = m * f x := by
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun v => (f v).den) hx
    refine ⟨(d:ℤ) * (f x).num,?_⟩
    change _ = (↑(∏ x ∈ S, (f x).den) : ℚ) * f x
    rw [hd,Int.cast_mul,Int.cast_natCast,Nat.cast_mul, mul_comm (↑(f x).den : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  have h0 := gen 0 (mem_insert_self _ _)
  refine ⟨m,hp,?_⟩
  intro x
  have hx : x ∈ AddSubmonoid.closure (G : Set (I → ℕ)) := by rw [hG]; trivial
  induction hx using AddSubmonoid.closure_induction with
  | mem x h => exact gen x (mem_insert_of_mem h)
  | zero => exact h0
  | add a b _ _ ia ib =>
    obtain ⟨z,hz⟩ := h0
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    refine ⟨u + v - z, ?_⟩
    push_cast
    rw [hu,hv,hz]
    linear_combination -(m:ℚ) * hf 0 a b (a+b) (zero_add _)

theorem natTest (f : (I → ℕ) → ℚ) (hf : Affine f) :
    tests {x | ∃ n : ℕ, f x = n} := by
  obtain ⟨m,hm,hg⟩ := denominator f hf
  choose g eq using hg
  have ha : Affine g := by
    intro a b c d e
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, Int.cast_add, eq,eq,eq,eq, ← mul_add, ← mul_add, hf a b c d e]
  have es : {x | ∃ n : ℕ, f x = n} = {x | ∃ n : ℕ, g x = (m:ℤ)*n} := by
    ext x
    apply exists_congr
    intro n
    rw [← Int.cast_inj (α := ℚ), eq, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_right_inj' (show (m:ℚ) ≠ 0 by positivity)]
  rw [es]
  exact progression g ha m hm

theorem zeroTest (f : (I → ℕ) → ℚ) (hf : Affine f) : tests {x | f x = 0} := by
  have hn : Affine (fun x => -f x) := by
    intro a b c d e
    simp only [← neg_add, hf a b c d e]
  have eq : {x | f x = 0} = {x | ∃ n : ℕ, f x = n} ∩ {x | ∃ n : ℕ, -f x = n} := by
    ext x
    constructor
    · intro h
      change f x = 0 at h
      exact ⟨⟨0,by simp [h]⟩,⟨0,by simp [h]⟩⟩
    · rintro ⟨⟨n,hn⟩,⟨k,hk⟩⟩
      change f x = 0
      linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) k]
  rw [eq]
  exact inter (natTest f hf) (natTest _ hn)

def rat (I : Type) : (I → ℕ) →+ (I → ℚ) := (Nat.castAddMonoidHom ℚ).compLeft I

omit [Fintype I] in
theorem ratInj : Function.Injective (rat I) := by
  intro x y e
  ext i
  exact_mod_cast (show (x i : ℚ) = y i from congrFun e i)

omit [Fintype I] in
theorem extendQ [Fintype J] (v : J → I → ℕ) (h : LinearIndependent ℕ v) :
    LinearIndependent ℚ (rat I ∘ v) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro f hf i
  have eq : ∑ j, (f j).toNat • v j = ∑ j, (-f j).toNat • v j := by
    apply ratInj
    rw [map_sum, map_sum, ← sub_eq_zero, ← sum_sub_distrib, ← hf]
    apply sum_congr rfl
    intro j _
    simp only [map_nsmul, Function.comp_apply]
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  have e := Fintype.linearIndependent_iffₛ.mp h _ _ eq i
  rw [← Int.toNat_sub_toNat_neg (f i), e, sub_self]

theorem cone [Fintype J] (u : I → ℕ) (v : J → I → ℕ) (hi : LinearIndependent ℕ v) :
    tests (Set.range (grid u v)) := by
  let M := Fintype.linearCombination ℚ (rat I ∘ v)
  obtain ⟨A,hA⟩ := M.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp
      (extendQ v hi)))
  let y := fun x => rat I x - rat I u
  let z := fun x => A (y x)
  have ey (r : J → ℕ) : y (grid u v r) = M (rat J r) := by
    simp only [y, grid, map_add, add_sub_cancel_left, M, map_sum, Fintype.linearCombination_apply]
    apply sum_congr rfl
    intro j _
    change rat I (r j • v j) = (r j : ℚ) • rat I (v j)
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  have ez (r : J → ℕ) : z (grid u v r) = rat J r := by
    unfold z
    rw [ey]
    exact LinearMap.congr_fun hA _
  have ay : Affine y := by
    intro a b c d e
    simp only [y, sub_add_sub_comm, ← map_add, e]
  have az : Affine z := by
    intro a b c d e
    simp only [z, ← map_add, ay a b c d e]
  have c1 : tests {x | ∀ j, ∃ n : ℕ, z x j = n} :=
    allOn fun j => natTest (fun x => z x j) (fun a b c d e => congrFun (az a b c d e) j)
  have c2 : tests {x | ∀ i, (y x - M (z x)) i = 0} := by
    apply allOn
    intro i
    apply zeroTest (fun x => (y x - M (z x)) i)
    intro a b c d e
    have E : (y a - M (z a)) + (y d - M (z d)) = (y b - M (z b)) + (y c - M (z c)) := by
      rw [sub_add_sub_comm, sub_add_sub_comm (y b), ay a b c d e, ← map_add M, ← map_add M,
        az a b c d e]
    exact congrFun E i
  have eq : Set.range (grid u v) =
      {x | ∀ j, ∃ n : ℕ, z x j = n} ∩ {x | ∀ i, (y x - M (z x)) i = 0} := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨fun j => ⟨r j, by rw [ez]; rfl⟩,fun i => by rw [ez,ey,sub_self];rfl⟩
    · rintro ⟨h1,h2⟩
      change ∀ j, ∃ n : ℕ, z x j = n at h1
      choose r hr using h1
      have e : z x = rat J r := funext hr
      have e2 : y x = M (z x) := sub_eq_zero.mp (funext h2)
      rw [e, ← ey] at e2
      exact ⟨r,ratInj (sub_left_inj.mp e2.symm)⟩
  rw [eq]
  exact inter c1 c2

theorem proper {s : Set (I → ℕ)} (h : IsProperLinearSet s) : tests s := by
  obtain ⟨u,T,hi,rfl⟩ := isProperLinearSet_iff.mp h
  let v : T → I → ℕ := Subtype.val
  have eq : u +ᵥ (AddSubmonoid.closure (T : Set (I → ℕ)) : Set (I → ℕ)) =
      Set.range (grid u v) := by
    ext x
    rw [Set.mem_vadd_set]
    simp only [SetLike.mem_coe, AddSubmonoid.mem_closure_finset', vadd_eq_add, Set.mem_range,
      grid, v]
    constructor
    · rintro ⟨_,⟨r,rfl⟩,e⟩
      exact ⟨r,e⟩
    · rintro ⟨r,e⟩
      exact ⟨_,⟨r,rfl⟩,e⟩
  rw [eq]
  exact cone u v hi

theorem disjoint {s : Set (I → ℕ)} (hs : IsSemilinearSet s) : Cover Tile s := by
  suffices h : tests s from tiled h.1
  obtain ⟨S,hS,hc,rfl⟩ := hs.isProperSemilinearSet
  clear hs
  induction S,hS using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact ⟨CountTiles.empty,by rw [Set.compl_empty]; exact single universal⟩
  | @insert a S _ _ ih =>
    rw [Set.sUnion_insert]
    exact CountCharts.union (proper (hc a (by simp))) (ih (fun t ht => hc t (by simp [ht])))

theorem semilinear [Fintype L] (a : (I → ℕ) → L)
    (ha : ∀ l, IsSemilinearSet {x | a x = l}) : Encoded a :=
  encode a (fun l => disjoint (ha l))

end CountSemilinear
