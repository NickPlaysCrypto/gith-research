import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic

/-!
# The odd-cycle minor in the switch line-sum matrix

Each row of the gadget supplies a 13-cycle. Expand the last row of its
incidence matrix. The surviving cofactors are triangular with unit diagonal.
-/

namespace Switch.OddMinor

open Matrix

abbrev I := Fin 13

def cycle : Matrix I I ℤ := Matrix.of fun i j => if j = i ∨ j = i + 1 then 1 else 0

theorem upper_cofactor :
    (cycle.submatrix (Fin.last 12).succAbove (Fin.last 12).succAbove).det = 1 := by
  rw [Fin.succAbove_last]
  apply (det_of_isUpperTriangular (M := cycle.submatrix Fin.castSucc Fin.castSucc) ?_).trans
  · simp [cycle]
  · intro i j h
    change j < i at h
    simp [cycle, Fin.ext_iff, Fin.val_add]
    omega

theorem lower_cofactor :
    (cycle.submatrix (Fin.last 12).succAbove (0 : Fin 13).succAbove).det = 1 := by
  rw [Fin.succAbove_last]
  apply (det_of_isLowerTriangular _ ?_).trans
  · have h (i : Fin 12) : cycle i.castSucc i.succ = 1 := by
      simp [cycle, Fin.ext_iff, Fin.val_add]
      omega
    simp only [submatrix_apply, Fin.zero_succAbove, h, Finset.prod_const_one]
  · intro i j h
    change i < j at h
    simp [cycle, Fin.ext_iff, Fin.val_add]
    omega

theorem cycle_det : cycle.det = 2 := by
  rw [det_succ_row cycle (Fin.last 12)]
  have h : (0 : Fin 13) ≠ Fin.last 12 := by decide
  rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last 12} : Finset (Fin 13))) ?_,
      Finset.sum_pair h, lower_cofactor, upper_cofactor]
  · have h0 : cycle (Fin.last 12) 0 = 1 := by decide
    have h1 : cycle (Fin.last 12) (Fin.last 12) = 1 := by decide
    rw [h0,h1]
    norm_num
  · intro j _ hj
    have hh : (Fin.last 12 : Fin 13) + 1 = 0 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [cycle, Matrix.of_apply, hh, (not_or.mp hj).1, (not_or.mp hj).2,
      or_self, if_false, mul_zero, zero_mul]

/-! ## The local slots and the thirteen columns -/

inductive Color where
  | A | B | C
  deriving DecidableEq

/-- Four terminals, two BC interiors, three CA interiors, three AB interiors.
Each name labels one left and one right copy per row. -/
inductive Slot where
  | P | Q | Y | Z | T | V | U | W | E | XP | XY | XZ
  deriving DecidableEq

open Color Slot

abbrev Cell (V : Type) := Color × V × V

inductive Line (V : Type) where
  | left : Color → V → Line V
  | right : Color → V → Line V
  | cross : V → V → Line V

open Line

/-- Positive color demand at a slot. -/
def demand : Slot → Color → Bool
  | P | Q | Y | Z => fun _ => true
  | T | V => fun k => decide (k ≠ A)
  | U | W | E => fun k => decide (k ≠ B)
  | XP | XY | XZ => fun k => decide (k ≠ C)

/-- The two direct edges, the BC paths and the CA paths, before connecting
the AB paths across rows. -/
def fixedEdge : Slot → Slot → Bool
  | P, Q | Q, P => true
  | P, T | Z, T | T, P | T, Z => true
  | Q, V | Y, V | V, Q | V, Y => true
  | Q, U | U, U | U, Q => true
  | Y, W | W, W | W, Y => true
  | Z, E | E, E | E, Z => true
  | _, _ => false

def column : I → Cell Slot
  | 0 => (C,Q,V)
  | 1 => (C,Y,V)
  | 2 => (C,Y,W)
  | 3 => (C,W,W)
  | 4 => (C,W,Y)
  | 5 => (C,V,Y)
  | 6 => (C,V,Q)
  | 7 => (C,P,Q)
  | 8 => (A,P,Q)
  | 9 => (A,U,Q)
  | 10 => (A,U,U)
  | 11 => (A,Q,U)
  | 12 => (C,Q,U)

def row : I → Line Slot
  | 0 => right C V
  | 1 => left C Y
  | 2 => right C W
  | 3 => left C W
  | 4 => right C Y
  | 5 => left C V
  | 6 => right C Q
  | 7 => cross P Q
  | 8 => right A Q
  | 9 => left A U
  | 10 => right A U
  | 11 => cross Q U
  | 12 => left C Q

def hit {V : Type} [DecidableEq V] : Line V → Cell V → Bool
  | left k x, (c,l,_) => decide (k = c ∧ x = l)
  | right k y, (c,_,r) => decide (k = c ∧ y = r)
  | cross x y, (_,l,r) => decide (x = l ∧ y = r)

theorem local_support : ∀ j : I, demand (column j).2.1 (column j).1 = true ∧
    demand (column j).2.2 (column j).1 = true ∧
    fixedEdge (column j).2.1 (column j).2.2 = true := by decide

theorem local_hits : ∀ i j : I,
    hit (row i) (column j) = true ↔ j = i ∨ j = i + 1 := by decide

/-! ## The full binary support, with arbitrary AB wiring -/

variable {m : ℕ}

abbrev Vertex (m : ℕ) := Fin m × Slot
abbrev Index (m : ℕ) := I × Fin m

inductive Port where
  | p | y | z

abbrev Source (m : ℕ) := Fin m × Port
abbrev Wiring (m : ℕ) := Source m → Source m

def terminal (s : Source m) : Vertex m :=
  (s.1, match s.2 with | .p => P | .y => Y | .z => Z)

def interior (s : Source m) : Vertex m :=
  (s.1, match s.2 with | .p => XP | .y => XY | .z => XZ)

/-- The word port Y starts on the right. The other two start on the left.
The two private interiors always retain their source label. -/
def endpoints (d : Wiring m) (s : Source m) : Vertex m × Vertex m :=
  match s.2 with
  | .y => (terminal (d s), terminal s)
  | .p | .z => (terminal s, terminal (d s))

def edge (d : Wiring m) (l r : Vertex m) : Prop :=
  (l.1 = r.1 ∧ fixedEdge l.2 r.2 = true) ∨
  ∃ s : Source m, (l = (endpoints d s).1 ∧ r = interior s) ∨
    (l = interior s ∧ r = interior s) ∨ (l = interior s ∧ r = (endpoints d s).2)

/-- Rows of the full matrix are the positive binary margins. -/
def positive (d : Wiring m) : Line (Vertex m) → Prop
  | left k l => demand l.2 k = true
  | right k r => demand r.2 k = true
  | cross l r => edge d l r

/-- Columns are all cells surviving the three binary margins. -/
def allowed (d : Wiring m) (c : Cell (Vertex m)) : Prop :=
  demand c.2.1.2 c.1 = true ∧ demand c.2.2.2 c.1 = true ∧ edge d c.2.1 c.2.2

theorem positive_of_hit {d : Wiring m} {c : Cell (Vertex m)} {l : Line (Vertex m)}
    (hc : allowed d c) (h : hit l c = true) : positive d l := by
  obtain ⟨k,x,y⟩ := c
  cases l <;> simp only [hit, decide_eq_true_eq] at h <;>
    rcases h with ⟨rfl, rfl⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

def taggedCell (r : Fin m) (c : Cell Slot) : Cell (Vertex m) :=
  (c.1, (r, c.2.1), (r, c.2.2))

def taggedLine (r : Fin m) : Line Slot → Line (Vertex m)
  | left k x => left k (r, x)
  | right k y => right k (r, y)
  | cross x y => cross (r, x) (r, y)

/-- Every line fixes at least one private vertex, so no other row contributes. -/
theorem tagged_hit (r s : Fin m) (l : Line Slot) (c : Cell Slot) :
    hit (taggedLine r l) (taggedCell s c) = true ↔ r = s ∧ hit l c = true := by
  obtain ⟨k,x,y⟩ := c
  cases l <;> simp [hit, taggedLine, taggedCell, and_assoc, and_left_comm, and_comm]

/-- This describes the entire intersection with all 13m selected cells. -/
theorem selected_hit (i j : I) (r s : Fin m) :
    hit (taggedLine r (row i)) (taggedCell s (column j)) = true ↔
      r = s ∧ (j = i ∨ j = i + 1) := by
  rw [tagged_hit, local_hits]

def selectedColumn (d : Wiring m) (j : Index m) : {c // allowed d c} :=
  ⟨taggedCell j.2 (column j.1), by
    obtain ⟨hl, hr, he⟩ := local_support j.1
    exact ⟨hl, hr, Or.inl ⟨rfl, he⟩⟩⟩

def selectedRow (d : Wiring m) (i : Index m) : {l // positive d l} :=
  ⟨taggedLine i.2 (row i.1), positive_of_hit (selectedColumn d i).property
      ((selected_hit i.1 i.1 i.2 i.2).mpr ⟨rfl, Or.inl rfl⟩)⟩

def lineMatrix (d : Wiring m) : Matrix {l // positive d l} {c // allowed d c} ℤ :=
  Matrix.of fun l c => if hit l.val c.val then 1 else 0

def minor (d : Wiring m) : Matrix (Index m) (Index m) ℤ :=
  (lineMatrix d).submatrix (selectedRow d) (selectedColumn d)

theorem minor_block (d : Wiring m) :
    minor d = Matrix.blockDiagonal (fun _ : Fin m => cycle) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [blockDiagonal_apply]
  change (if hit (taggedLine r (row i)) (taggedCell s (column j)) then (1 : ℤ) else 0) =
    if r = s then cycle i j else 0
  simp only [selected_hit]
  by_cases h : r = s <;> simp [h, cycle]

theorem minor_det (d : Wiring m) : (minor d).det = (2 : ℤ) ^ m := by
  rw [minor_block, det_blockDiagonal]
  simp [cycle_det]

theorem minor_order (m : ℕ) : Fintype.card (Index m) = 13 * m := by
  simp [Index, I]

theorem rows_injective (d : Wiring m) : Function.Injective (selectedRow d) := by
  intro i j h
  by_contra hn
  have hz : (minor d).det = 0 := det_zero_of_row_eq hn (by
    ext k
    rw [minor, submatrix_apply, submatrix_apply, h])
  rw [minor_det] at hz
  exact pow_ne_zero m (by decide : (2 : ℤ) ≠ 0) hz

theorem columns_injective (d : Wiring m) : Function.Injective (selectedColumn d) := by
  intro i j h
  by_contra hn
  have hz : (minor d).det = 0 := det_zero_of_column_eq hn (by
    intro k
    rw [minor, submatrix_apply, submatrix_apply, h])
  rw [minor_det] at hz
  exact pow_ne_zero m (by decide : (2 : ℤ) ≠ 0) hz

/-- For every wiring, the actual positive-line by allowed-cell matrix
contains a 13m-square minor of determinant 2^m. -/
theorem certificate (d : Wiring m) :
    Fintype.card (Index m) = 13 * m ∧
    Function.Injective (selectedRow d) ∧ Function.Injective (selectedColumn d) ∧
    ((lineMatrix d).submatrix (selectedRow d) (selectedColumn d)).det = (2 : ℤ) ^ m :=
  ⟨minor_order m, rows_injective d, columns_injective d, minor_det d⟩

/-! ## Integral cokernel -/

theorem minor_apply (d : Wiring m) (x : Index m → ℤ) (r : Fin m) (i : I) :
    (minor d).mulVec x (i,r) = x (i,r) + x (i+1,r) := by
  have hne : (i,r) ≠ (i+1,r) := by
    have hh : ∀ j : I, j ≠ j + 1 := by decide
    exact fun h => hh i (congrArg Prod.fst h)
  rw [minor_block, mulVec_apply, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({(i,r), (i+1,r)} : Finset (Index m))) ?_,
    Finset.sum_pair hne]
  · simp [Matrix.row, blockDiagonal_apply, cycle]
  · rintro ⟨j,s⟩ _ h
    by_cases hrs : r = s
    · subst s
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at h
      simp [Matrix.row, blockDiagonal_apply, cycle, h]
    · simp [Matrix.row, blockDiagonal_apply, hrs]

def alt (y : I → ℤ) : ℤ :=
  y 0 - y 1 + y 2 - y 3 + y 4 - y 5 + y 6 - y 7 + y 8 - y 9 + y 10 - y 11 + y 12

theorem alt_image (x : I → ℤ) : alt (fun i => x i + x (i+1)) = 2 * x 0 := by
  change (x 0 + x 1) - (x 1 + x 2) + (x 2 + x 3) - (x 3 + x 4) + (x 4 + x 5)
    - (x 5 + x 6) + (x 6 + x 7) - (x 7 + x 8) + (x 8 + x 9) - (x 9 + x 10)
    + (x 10 + x 11) - (x 11 + x 12) + (x 12 + x 0) = 2 * x 0
  omega

def recover (y : I → ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => t
  | n+1 => y (Fin.ofNat 13 n) - recover y t n

theorem recover_ok (y : I → ℤ) (t : ℤ) (h : alt y = 2 * t) (i : I) :
    recover y t i.val + recover y t (i+1 : I).val = y i := by
  by_cases hlast : i = 12
  · subst i
    change (y 11 - (y 10 - (y 9 - (y 8 - (y 7 - (y 6 - (y 5 - (y 4 -
      (y 3 - (y 2 - (y 1 - (y 0 - t)))))))))))) + t = y 12
    unfold alt at h
    omega
  · have hstep : (i+1 : I).val = i.val+1 := by
      exact (show ∀ j : I, j ≠ 12 → (j+1 : I).val = j.val+1 by decide) i hlast
    have hid : Fin.ofNat 13 i.val = i := by exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hstep, recover, hid]
    omega


/-- One parity per row. Alternating signs simplify the integral reconstruction. -/
def parity (m : ℕ) : (Index m → ℤ) →ₗ[ℤ] (Fin m → ZMod 2) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun y r => (alt (fun i => y (i,r)) : ZMod 2)
    map_zero' := by ext; simp [alt]
    map_add' := by
      intro x y
      funext r
      have h : alt (fun i => (x + y) (i,r)) =
          alt (fun i => x (i,r)) + alt (fun i => y (i,r)) := by
        simp only [alt, Pi.add_apply]
        omega
      exact (congrArg (fun z : ℤ => (z : ZMod 2)) h).trans (Int.cast_add _ _)
  }

theorem parity_apply (y : Index m → ℤ) (r : Fin m) :
    parity m y r = (alt (fun i => y (i,r)) : ZMod 2) := rfl

theorem parity_surjective (m : ℕ) : Function.Surjective (parity m) := by
  intro y
  refine ⟨fun q => ((y q.2).val : ℤ), ?_⟩
  funext r
  rw [parity_apply]
  simp [alt]

theorem parity_zero (y : Index m → ℤ) :
    parity m y = 0 ↔ ∀ r, (2 : ℤ) ∣ alt (fun i => y (i,r)) := by
  simp only [funext_iff, parity_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_ofNat]

theorem minor_range (d : Wiring m) :
    LinearMap.range (minor d).mulVecLin = LinearMap.ker (parity m) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, parity_zero]
  constructor
  · rintro ⟨x,rfl⟩ r
    refine ⟨x (0,r), ?_⟩
    simp only [Matrix.mulVecLin_apply, minor_apply]
    exact alt_image (fun i => x (i,r))
  · intro h
    choose t ht using h
    refine ⟨fun q => recover (fun i => y (i,q.2)) (t q.2) q.1.val, ?_⟩
    funext ⟨i,r⟩
    rw [Matrix.mulVecLin_apply, minor_apply]
    exact recover_ok (fun j => y (j,r)) (t r) (ht r) i

/-- The integral cokernel has exactly one independent factor of order two per row. -/
noncomputable def cokernelEquiv (d : Wiring m) :
    ((Index m → ℤ) ⧸ LinearMap.range (minor d).mulVecLin) ≃ₗ[ℤ] (Fin m → ZMod 2) :=
  (Submodule.quotEquivOfEq _ _ (minor_range d)).trans
    ((parity m).quotKerEquivOfSurjective (parity_surjective m))


end Switch.OddMinor
