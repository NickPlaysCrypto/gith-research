import ParityStrips.Design

/-! Exactly 2^w sums of the w coordinates already exhaust the fixed field. -/
open Polynomial Finset
noncomputable section
open scoped Classical
namespace ParityStrips

variable {w : ℕ} {y : K} {L : Form} {t : K}

def row (L : Form) (t : K) (i : Fin w) := path L t (i.val+1)
def label (L : Form) (t : K) (i : Fin w) := diag L t (row L t i)
def synth (L : Form) (t : K) (c : Fin w → Bit) := ∑ i, bit (c i) * row L t i

theorem orth (g : Good L t w) (i j : Fin w) :
    L (row L t i * row L t j) = if i = j then 1 else 0 := by
  unfold row
  rcases le_total j.val i.val with h|h
  · rw [orthogonal L t g i.val i.isLt.le j.val h j.isLt]; simp only [Fin.val_inj]
  · rw [mul_comm, orthogonal L t g j.val j.isLt.le i.val h i.isLt]; simp only [Fin.val_inj, eq_comm (a:=j)]

theorem recover (g : Good L t w) (c : Fin w → Bit) (j : Fin w) :
    L (synth L t c * row L t j) = c j := by
  simp [synth, sum_mul, map_sum, mul_assoc, scalar, orth g]

theorem fixed_path (L : Form) (ht : F w t = t) (n : ℕ) : F w (path L t n) = path L t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [path]
  | one => simp [path]
  | more k ih ih' =>
    rw [path.eq_3, map_add, map_mul, map_add, ht, Fbit, ih, ih']

theorem complete (hw : 0 < w) (ht : F w t = t) (g : Good L t w)
    (x : K) (hx : F w x = x) : ∃ c : Fin w → Bit, synth L t c = x := by
  let p : K[X] := X^(2^w) - X
  have hdeg : p.natDegree = 2^w := by
    have h : (X : K[X]).natDegree < ((X : K[X])^(2^w)).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact one_lt_pow₀ (by decide) (ne_of_gt hw)
    rw [show p = _ from rfl, natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]
  have hp : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hdeg.symm
  have root (v : K) (hv : F w v = v) : v ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    simp [p, sub_eq_zero]
    exact hv
  let s := (univ : Finset (Fin w → Bit)).image (synth L t)
  have sub : s ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    apply root
    simp [synth, map_sum, Fbit, row, fixed_path L ht]
  have inj : Function.Injective (synth L t (w:=w)) := by
    intro a b h
    funext j
    rw [← recover g a j, h, recover g]
  have hs : s.card = 2^w := by
    rw [show s = _ from rfl, card_image_of_injective _ inj, card_univ]
    simp [Bit, ZMod.card]
  have eq : s = p.roots.toFinset :=
    eq_of_subset_of_card_le sub (by rw [hs, ← hdeg]; exact (Multiset.toFinset_card_le _).trans p.card_roots')
  have hm := root x hx
  rw [← eq] at hm
  exact (mem_image.mp hm).imp fun _ h => h.2

theorem endpoint (hw : 0 < w) (ht : F w t = t) (g : Good L t w) :
    path L t (w+1) = 0 := by
  obtain ⟨c,hc⟩ := complete hw ht g _ (fixed_path L ht (w+1))
  have hz (j : Fin w) : c j = 0 := by
    rw [← recover g c j, hc, row, orthogonal L t g w le_rfl j.val j.isLt.le j.isLt,
      if_neg (ne_of_gt j.isLt)]
  rw [← hc]
  simp [synth,hz]

end ParityStrips
