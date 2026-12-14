import Invariant.Fiber
import Invariant.PowerSum

namespace Invariant

/-- Read the selected rows and undo their signs. This also rules out compression to fewer rows. -/
theorem C1_leftInverse {n m : ℕ} (T : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ))
    (pres : ∀ x, powerSum 4 (T x) = powerSum 4 x) :
    (∃ S : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ), Function.LeftInverse S T) ∧ n ≤ m := by
  obtain ⟨row,sign,hs,form⟩ := C1_rigidity T pres
  let S : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) := {
    toFun := fun y i => sign i * y (row i)
    map_add' := fun _ _ => funext fun _ => mul_add ..
    map_smul' := fun r y => by ext i; change _ * (r * _) = r * (_ * _); ring }
  refine ⟨⟨S,fun x => funext fun i => ?_⟩,by simpa using Fintype.card_le_of_injective row row.injective⟩
  change sign i * T x (row i) = x i
  rw [form, Finset.sum_apply, Finset.sum_eq_single i]
  · rcases hs i with h|h <;> simp [spike,h]
  · intro j _ hj
    simp [spike, row.injective.ne (Ne.symm hj)]
  · simp

namespace Counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The difference in nonunit counts, ignoring the units determined by mass. -/
def discrepancy (a b : Counts ι) : ℕ :=
  ∑ i, (a.other i - b.other i + (b.other i - a.other i))

private def keep (k : ι → ℕ) (c : Counts ι) : Counts ι :=
  ⟨c.units,fun i => c.other i + k i⟩

omit [Fintype ι] in
private theorem keep_expand (k : ι → ℕ) {w : ι → ℕ} {a b : Counts ι}
    (e : Expand w a b) : Expand w (keep k a) (keep k b) := by
  cases e with
  | one c i =>
    have h : keep k (addItem c i) = addItem (keep k c) i := by
      apply Counts.ext
      · rfl
      funext j
      simp [keep,addItem,Nat.add_right_comm]
    rw [h]
    exact Expand.one (keep k c) i

omit [Fintype ι] in
private theorem keep_path (k : ι → ℕ) {w : ι → ℕ} {a b n}
    (p : Steps (fun x y => Expand w x y ∨ Expand w y x) n a b) :
    Steps (fun x y => Expand w x y ∨ Expand w y x) n (keep k a) (keep k b) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (e.imp (keep_expand k) (keep_expand k)) ih

private theorem expand_gap {w : ι → ℕ} {a b : Counts ι} (e : Expand w a b) (t : Counts ι) :
    discrepancy a t ≤ discrepancy b t + 1 ∧ discrepancy b t ≤ discrepancy a t + 1 := by
  cases e with
  | one c i =>
    let f := fun j => c.other j - t.other j + (t.other j - c.other j)
    let g := fun j => (addItem c i).other j - t.other j + (t.other j - (addItem c i).other j)
    change (∑ j, g j) ≤ (∑ j, f j) + 1 ∧ (∑ j, f j) ≤ (∑ j, g j) + 1
    have rest : ∑ j ∈ Finset.univ.erase i, g j = ∑ j ∈ Finset.univ.erase i, f j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [f,g,addItem,(Finset.mem_erase.mp hj).1]
    rw [← Finset.univ.add_sum_erase f (Finset.mem_univ i),
        ← Finset.univ.add_sum_erase g (Finset.mem_univ i),rest]
    have inc : g i ≤ f i + 1 ∧ f i ≤ g i + 1 := by
      simp [f,g,addItem]
      omega
    omega

private theorem gap_le_length {w : ι → ℕ} {a b n}
    (p : Steps (fun x y => Expand w x y ∨ Expand w y x) n a b) : discrepancy a b ≤ n := by
  induction p with
  | nil => simp [discrepancy]
  | @cons a m b n e _ ih =>
    rcases e with h|h
    · have := (expand_gap h b).1
      omega
    · have := (expand_gap h b).2
      omega

/-- Preserve every item shared by the endpoints. Expand only the surplus,
then reverse the expansion of the missing items. This gives a shortest path. -/
theorem C3_shortest {w : ι → ℕ} (a b : Counts ι) (h : mass w a = mass w b) :
    Steps (fun x y => Expand w x y ∨ Expand w y x) (discrepancy a b) a b ∧
    ∀ n, Steps (fun x y => Expand w x y ∨ Expand w y x) n a b → discrepancy a b ≤ n := by
  let k := fun i => min (a.other i) (b.other i)
  let trim := fun x : Counts ι => (⟨x.units,fun i => x.other i - k i⟩ : Counts ι)
  have restore (x : Counts ι) (hx : ∀ i, k i ≤ x.other i) : keep k (trim x) = x := by
    apply Counts.ext
    · rfl
    · exact funext fun i => Nat.sub_add_cancel (hx i)
  have ha := restore a (fun _ => min_le_left ..)
  have hb := restore b (fun _ => min_le_right ..)
  have weight (x : Counts ι) : mass w (keep k x) = mass w x + ∑ i, w i * k i := by
    simp [mass,keep,Nat.mul_add,Finset.sum_add_distrib,Nat.add_assoc]
  have reduced : mass w (trim a) = mass w (trim b) := by
    rw [← ha, ← hb,weight,weight] at h
    omega
  have length : discrepancy a b = (trim a).remaining + (trim b).remaining := by
    rw [discrepancy,remaining,remaining,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [trim,k]
    omega
  refine ⟨?_, fun _ p => gap_le_length p⟩
  have p := keep_path k (C3_connect w (trim a) (trim b) reduced)
  rwa [ha,hb,← length] at p

/-- In this move system mass is a complete reachability invariant. -/
theorem C3_reachable_iff {w : ι → ℕ} (a b : Counts ι) :
    (∃ n, Steps (fun x y => Expand w x y ∨ Expand w y x) n a b) ↔ mass w a = mass w b := by
  constructor
  · rintro ⟨_,p⟩
    induction p with
    | nil => rfl
    | cons e _ ih =>
      rcases e with h|h
      · exact (C3_conserves h).trans ih
      · exact (C3_conserves h).symm.trans ih
  · intro h
    exact ⟨_,(C3_shortest a b h).1⟩

end Counts
end Invariant
