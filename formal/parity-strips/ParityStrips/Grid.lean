import ParityStrips.Monomers
import ParityStrips.Boundary

/-! Open rectangular strips, with unit dimers and row-dependent monomer weights.
A mask is the set of rows occupied by horizontal edges crossing the cut.
Each column tries all subsets of monomers and all subsets of adjacent vertical
edges. The stamp equality rejects repeated occupancy. J sends the unused sites
to the outgoing horizontal edges. Both exterior masks are empty. -/
open Finset
open scoped Classical
noncomputable section
namespace ParityStrips
variable {w : ℕ} {R : Type} [CommRing R]

def vertical (w : ℕ) (e : Fin (w-1)) : Wire (Fin w) :=
  ⟨⟨e.val,by omega⟩, ⟨e.val+1,by omega⟩⟩

def column (a : Fin w → R) : Op (Fin w) R :=
  J * (fill (vertical w) univ * singles a univ)

def strip (a : Fin w → R) (n : ℕ) : State (Fin w) R := (column a ^ n) empty

def partition (a : Fin w → R) (n : ℕ) : R := strip a n ∅

theorem strip_zero (a : Fin w → R) : strip a 0 = empty := by simp [strip]
theorem strip_next (a : Fin w → R) (n : ℕ) : strip a (n+1) = column a (strip a n) := by
  rw [strip, pow_succ', Module.End.mul_apply, strip]

def adj (u : Fin w → R) := ∑ e, (vertical w e).act u

theorem path_adj {L : Form} {t : K} (hw : 0 < w) (ht : F w t = t) (g : Good L t w)
    (i : Fin w) :
    adj (row L t) i = path L t (i.val+2) + path L t i.val := by
  unfold adj
  simp only [Finset.sum_apply, Wire.act, sum_add_distrib]
  congr 1
  · by_cases h : i.val+1 < w
    · let a : Fin (w-1) := ⟨i.val,by omega⟩
      rw [sum_eq_single a]
      · exact if_pos (Fin.ext rfl)
      · intro b _ hb
        exact if_neg (fun e => hb (Fin.ext (congrArg (fun z : Fin w => z.val) e.symm)))
      · simp
    have e : i.val+2 = w+1 := by omega
    rw [e, endpoint hw ht g]
    apply sum_eq_zero
    intro b _
    apply if_neg
    intro eq
    have he : i.val = b.val := congrArg Fin.val eq
    omega
  · by_cases h : 0 < i.val
    · let a : Fin (w-1) := ⟨i.val-1,by omega⟩
      have ha : a.val+1 = i.val := by dsimp [a]; omega
      rw [sum_eq_single a]
      · rw [if_pos (Fin.ext ha.symm)]
        exact congrArg (path L t) ha
      · intro b _ hb
        apply if_neg
        intro e
        have he : i.val = b.val+1 := congrArg Fin.val e
        exact hb (Fin.ext (by omega))
      · simp
    rw [show i.val = 0 by omega, path.eq_1]
    apply sum_eq_zero
    intro b _
    apply if_neg
    intro e
    have he : i.val = b.val+1 := congrArg Fin.val e
    omega

theorem eigen {L : Form} {t : K} (hw : 0 < w) (ht : F w t = t) (g : Good L t w) :
    adj (row L t (w:=w)) + (fun i => bit (label L t i)) * row L t = t • row L t := by
  funext i
  rw [Pi.add_apply, path_adj hw ht g, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, path.eq_3]
  unfold label row
  rw [add_mul, add_assoc, add_assoc, ← add_assoc (path L t i.val), CharTwo.add_self_eq_zero,
    zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem column_create [CharP R 2] (a u : Fin w → R) :
    column a * create u = lower u * column a := by
  have h := (fill_properties (vertical w) univ u).2.1
  rw [column, ← mul_assoc (lower u), ← Jcreate, mul_assoc J, mul_assoc J, ← mul_assoc (create u), h,
    mul_assoc (fill _ _) (create u), singles_create, mul_assoc]

theorem column_lower [CharP R 2] (a u : Fin w → R) (ha : ∀ i, a i = 0 ∨ a i = 1)
    {t : R} (he : adj u + a*u = t • u) :
    create u * column a = column a *
      (lower u + t • create u + (∑ i, a i*u i) • (1 : Op (Fin w) R)) := by
  have h := (fill_properties (vertical w) univ u).2.2
  have hs := (singles_properties a ha univ u).2
  rw [shift_full] at hs
  have ht : create (adj u) + create (a*u) = t • create u := by
    rw [← create_add, he]
    simp [create, Finset.smul_sum, mul_smul]
  rw [column, ← mul_assoc, ← Jlower, mul_assoc, ← mul_assoc (lower u), h, mul_assoc _ _ (singles _ _),
    add_mul, hs, singles_create, ← mul_add, ← ht]
  unfold adj
  simp only [mul_assoc]
  congr 3
  abel

theorem strip_nonzero [CharP R 2] [Nontrivial R] (a : Fin w → R)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (n : ℕ) : strip a n ≠ 0 := by
  induction n with
  | zero =>
    rw [strip_zero]
    intro h
    have := congrFun h ∅
    simp [empty] at this
  | succ n ih =>
    rw [strip_next, column]
    intro h
    have he := congrArg (J : Op (Fin w) R) h
    rw [map_zero] at he
    change ((J*J) * (fill (vertical w) univ * singles a univ) : Op (Fin w) R) (strip a n) = 0 at he
    rw [JJ, one_mul, Module.End.mul_apply] at he
    apply ih
    apply (singles_properties a ha univ a).1
    apply (fill_properties (vertical w) univ a).1
    rwa [map_zero, map_zero]

end ParityStrips
