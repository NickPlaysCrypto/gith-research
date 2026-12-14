import DimerBounds.Moments
import Mathlib.Tactic.FinCases

/-! A lower bound for the number of signed subset products.
No independence of products or arithmetic hypothesis is needed here. -/

open Finset
open scoped Classical
noncomputable section
namespace DimerStrip

variable {m : ℕ}

def subProducts (x : Fin m → ℝ) (S : Finset (Fin m)) : Finset ℝ :=
  S.powerset.image (fun U => ∏ i ∈ U, x i)

lemma subProducts_count (x : Fin m → ℝ) (hx : ∀ i, 1 < x i)
    (hinj : Function.Injective x) (S : Finset (Fin m)) :
    S.card * (S.card + 1) + 2 ≤ 2 * (subProducts x S).card := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    rcases S.eq_empty_or_nonempty with h0 | hne
    · simp [h0, subProducts]
    obtain ⟨i, hi, hmax⟩ := exists_max_image S x hne
    let T := S.erase i
    let U := insert (1 : ℝ) (T.image x)
    let P := ∏ j ∈ S, x j
    let Q := ∏ j ∈ T, x j
    have hp (j) := zero_lt_one.trans (hx j)
    have ppos : 0 < P := prod_pos fun j _ => hp j
    have qpos : 0 < Q := prod_pos fun j _ => hp j
    have memT : T ⊆ S := erase_subset _ _
    have mx : P = Q * x i := (prod_erase_mul S x hi).symm
    have info (v : ℝ) (hv : v ∈ U) : 0 < v ∧ v < x i := by
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨zero_lt_one, hx i⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact ⟨hp j, lt_of_le_of_ne (hmax j (memT hj)) (fun he => (mem_erase.mp hj).1 (hinj he))⟩
    let V := U.image (fun v => P / v)
    have newcard : V.card = T.card + 1 := by
      have good : Set.InjOn (fun v => P / v) (↑U : Set ℝ) := by
        intro a ha b hb he
        exact ((mul_right_inj' ppos.ne').mp ((div_eq_div_iff (info a ha).1.ne'
          (info b hb).1.ne').mp he)).symm
      have none : (1 : ℝ) ∉ T.image x := by
        intro hc
        obtain ⟨j,_,hj⟩ := mem_image.mp hc
        exact (hx j).ne' hj
      unfold V
      rw [card_image_of_injOn good]
      unfold U
      rw [card_insert_of_notMem none, card_image_of_injective _ hinj]
    have disj : Disjoint (subProducts x T) V := by
      rw [disjoint_left]
      intro y hy hv
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
      have le : (∏ j ∈ A, x j) ≤ Q := prod_le_prod_of_subset_of_one_le
        (mem_powerset.mp hA) (fun j _ => (hp j).le) (fun j _ _ => (hx j).le)
      obtain ⟨v,hv,he⟩ := mem_image.mp hv
      have lt : Q < P / v := (lt_div_iff₀ (info v hv).1).mpr
        (mx.symm ▸ mul_lt_mul_of_pos_left (info v hv).2 qpos : Q * v < P)
      exact le.not_gt (he ▸ lt)
    have sub : subProducts x T ∪ V ⊆ subProducts x S := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨A, mem_powerset.mpr ((mem_powerset.mp hA).trans memT), rfl⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_image.mpr ⟨S, mem_powerset.mpr (Subset.refl _), (div_one P).symm⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨S.erase j, mem_powerset.mpr (erase_subset _ _),
        (eq_div_iff (hp j).ne').mpr (prod_erase_mul S x (memT hj))⟩
    have bound := card_le_card sub
    rw [card_union_of_disjoint disj, newcard] at bound
    have hc : T.card + 1 = S.card := card_erase_add_one hi
    have ih' := ih T (erase_ssubset hi)
    rw [← hc]
    nlinarith

/-- The three choices stand for exponent 0, +1 and -1. -/
def pick {K : Type} [DivisionCommMonoid K] (a : K) (d : Fin 3) : K :=
  if d = 0 then 1 else if d = 1 then a else a⁻¹

def base (x : Fin m → ℝ) (d : Fin m → Fin 3) : ℝ := ∏ i, pick (x i) (d i)

theorem quadratic_support (x : Fin m → ℝ) (hx : ∀ i, 1 < x i)
    (hinj : Function.Injective x) : m*(m+1)+1 ≤ (univ.image (base x)).card := by
  let S := subProducts x univ
  let I := S.image (fun y => y⁻¹)
  have ge (v : ℝ) (h : v ∈ S) : 1 ≤ v := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact one_le_prod fun i _ => (hx i).le
  have overlap : S ∩ I ⊆ {1} := by
    intro v hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_singleton.mpr (le_antisymm (inv_le_one_of_one_le₀ (ge _ hy)) (ge _ hv))
  have both : S ∪ I ⊆ univ.image (base x) := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨T,_,rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨fun i => if i ∈ T then 1 else 0, mem_univ _, ?_⟩
      unfold base
      have he := prod_ite_mem univ T x
      rw [univ_inter] at he
      refine Eq.trans (prod_congr rfl ?_) he
      intro i _
      by_cases h : i ∈ T <;> simp [pick, h]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun i => if i ∈ T then 2 else 0, mem_univ _, ?_⟩
    rw [← prod_inv_distrib]
    unfold base
    have he := prod_ite_mem univ T (fun i => (x i)⁻¹)
    rw [univ_inter] at he
    refine Eq.trans (prod_congr rfl ?_) he
    intro i _
    by_cases h : i ∈ T <;> simp [pick, h]
  have hi : I.card = S.card := card_image_of_injective _ inv_injective
  have hct : m*(m+1)+2 ≤ 2*S.card := by
    simpa only [card_univ, Fintype.card_fin] using subProducts_count x hx hinj univ
  have hcap := card_le_card overlap
  rw [card_singleton] at hcap
  have := card_union_add_card_inter S I
  exact le_trans (by omega) (card_le_card both)

end DimerStrip
