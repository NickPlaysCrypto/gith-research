import Slices

/-! A common schedule of linear length for every capped history. -/
noncomputable section
namespace CountSchedule
open Finset CountWords CountLaw CountCaps CountSlices CountFactory
open scoped Classical

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] {N : ℕ}

theorem rangeMono (x : ℝ) (m n : ℕ) (h : n ≤ m) :
    (∏ j : Fin m, if j.val < n then x else 1) = x ^ n := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < n then x else 1)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prod_range_add, prod_ite_of_true (fun j hj => mem_range.mp hj)]
  simp

theorem jointMono (M : ℕ) (v : I → ℕ) (hv : ∀ i, v i ≤ M) :
    ∃ n, ∀ p, mass (Prod.fst : I × Fin M → I) n p = mon v p := by
  let f : I × Fin M → Bool → ℕ := fun i b => if i.2.val < v i.1 ∧ b = false then 0 else 1
  refine ⟨fun w => ∏ i, f i (w i), ?_⟩
  intro p
  let g : I × Fin M → Bool → ℝ := fun i b => f i b * bit (p i.1) b
  have hg (i : I × Fin M) : ∑ b, g i b = if i.2.val < v i.1 then p i.1 else 1 := by
    by_cases h : i.2.val < v i.1 <;> simp [g, f, bit, h]
  have em : mass (Prod.fst : I × Fin M → I) (fun w => ∏ i, f i (w i)) p =
      ∏ i, ∑ b, g i b := by
    let _ : DecidableEq (I × Fin M) := fun a b => Classical.propDecidable (a=b)
    rw [Fintype.prod_sum g]
    simp only [mass, g, prob, Nat.cast_prod, prod_mul_distrib]
  rw [em, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => by simp_rw [hg]; exact rangeMono _ _ _ (hv i)

theorem growth (u : H → I → ℕ) (T : H → Finset (I → ℕ)) :
    ∃ B : ℕ, ∀ (N : ℕ) (h : H) (b : T h → Fin (N+1)) (i : I),
      shift (N := N) (base (u h) (T h) b) i ≤ B*(N+1) := by
  let k := fun h i => u h i + ∑ v : T h, v.val i
  refine ⟨∑ h, ∑ i, k h i, ?_⟩
  intro N h b i
  have e : k h i ≤ ∑ j, ∑ a, k j a :=
    (single_le_sum (f := k h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun j => ∑ a, k j a) (fun _ _ => Nat.zero_le _) (mem_univ h))
  apply le_trans _ (Nat.mul_le_mul_right (N+1) e)
  apply le_trans (Nat.sub_le _ _)
  change u h i + ∑ v : T h, (b v).val * v.val i ≤
    (u h i + ∑ v : T h, v.val i) * (N+1)
  rw [add_mul, sum_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (sum_le_sum fun v _ => by rw [mul_comm (v.val i)]; exact Nat.mul_le_mul_right _ (b v).isLt.le)

def gadget (S : Finset (I → ℕ)) : Option (Finset I × S.powerset) → (I → ℝ) → ℝ
  | none, p => 1-den S p
  | some (U,V), p => missing U p * den (S \ V.val) p

theorem fixed (S : Finset (I → ℕ)) :
    ∃ (A : Type) (_ : Fintype A) (s : A → I), ∀ z, ∃ n, ∀ p, mass s n p = gadget S z p := by
  have hg : ∀ z, Virtual (gadget S z) := by
    rintro (_ | ⟨U,V⟩)
    · exact (denBoth S).2
    · exact (bothMul (bothProd U (fun i p => 1-p i) (fun i _ => bothCompl (bothVar i)))
        (denBoth (S \ V.val))).1
  obtain ⟨A, _, s, h⟩ := common univ _ hg
  exact ⟨A, inferInstance, s, fun z => h z (mem_univ _)⟩

abbrev Row (T : H → Finset (I → ℕ)) (N : ℕ) := Option (Σ h, T h → Fin (N+1))

def demand (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (c : I → Fin (N+1)) : Row T N → (I → ℝ) → ℝ
  | none, p => 1-den S p
  | some ⟨h,b⟩, p => taskWeight S (u h) (T h) b c p

theorem schedules (S : Finset (I → ℕ)) (u : H → I → ℕ) (T : H → Finset (I → ℕ))
    (hs : ∀ h, T h ⊆ S) :
    ∃ A B : ℕ, ∀ N : ℕ, ∃ (W : Type) (_ : Fintype W) (s : W → I),
      Fintype.card W ≤ A + B*N ∧
      ∀ (c : I → Fin (N+1)) (z : Row T N), ∃ n, ∀ p, mass s n p = demand S u T c z p := by
  obtain ⟨V, _, t, ht⟩ := fixed S
  obtain ⟨K,hK⟩ := growth u T
  refine ⟨Fintype.card I * K + Fintype.card V, Fintype.card I * K, ?_⟩
  intro N
  let M := K*(N+1)
  let e : I × Fin M → I := Prod.fst
  refine ⟨(I × Fin M) ⊕ V, inferInstance, Sum.elim e t, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, M]
    exact le_of_eq (by ring)
  intro c z
  rcases z with (_ | ⟨h,b⟩)
  · obtain ⟨n,hn⟩ := ht none
    exact ⟨_, fun p => (padRight e t n p).trans (hn p)⟩
  by_cases he : clip N (base (u h) (T h) b) = c
  · have sub : free (T h) b ⊆ S := (filter_subset _ _).trans (hs h)
    obtain ⟨n,hn⟩ := ht (some (live c, ⟨free (T h) b,mem_powerset.mpr sub⟩))
    obtain ⟨m,hm⟩ := jointMono M _ (hK N h b)
    refine ⟨fun w => m (w ∘ Sum.inl) * n (w ∘ Sum.inr), ?_⟩
    intro p
    rw [joinMass, hn]
    change mass Prod.fst m p * _ = _
    rw [hm, demand, taskWeight, if_pos he]
    rfl
  · refine ⟨fun _ => 0, ?_⟩
    intro p
    simp [demand, taskWeight, he, mass]

end CountSchedule
