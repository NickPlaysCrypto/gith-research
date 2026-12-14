import ParityStrips.Delay
import ParityStrips.Gas
import ParityStrips.Specialize

/-! A single integral polynomial certifies the interacting model on every tail. -/
open Polynomial
open scoped Classical
noncomputable section
namespace ParityStrips

variable {w : ℕ} {b : Fin w → Bit}

def gasBlock (b : Fin w → Bit) : Matrix (Fin (2^w)) (Fin (2^w)) ℤ[X] :=
  Matrix.of fun i j => gas b (Polynomial.X : ℤ[X]) (2^w+1+i.val+j.val)

theorem gas_unit (hb : ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1) :
    atBit (gasBlock b).det ≠ 0 := by
  have hp := (integer_lifts hb _ (weights_spec b).2).1
  have he : (gasBlock b).map atBit =
      (hankel (partition (weights b)) (2^w) (2^w+1)).map (Int.castRingHom Bit) := by
    ext i j
    simp only [Matrix.map_apply,gasBlock,hankel,Matrix.of_apply,map_gas,map_partition,
      (weights_spec b).2]
    have ex : atBit Polynomial.X = 0 := by simp [atBit]
    rw [ex,gas,gas_zero]; rfl
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp (binary_rank (by positivity) hp (dvd_refl _)))).ne_zero

theorem gas_exact {η : ℝ} (h : atReal η (gasBlock b).det ≠ 0) :
    ExactOrder (gas b η) (2^w) := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero h
  apply certified (gasColumn b η) (2^w)
  have he : ((gasBlock b).map (atReal η)).col = fun j i : Fin (2^w) =>
      gas b η (2^w+1+i.val+j.val) := by
    funext j i
    simp only [Matrix.col_apply,gasBlock,Matrix.map_apply,Matrix.of_apply,map_gas]
    rw [show atReal η Polynomial.X = η by simp [atReal]]
  rw [he] at hi
  exact hi

theorem rational_gas (hb : ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1)
    {p q : ℕ} (hp : Even p) (hq : Odd q) :
    ExactOrder (gas b ((p : ℝ)/q)) (2^w) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    obtain ⟨a,ha⟩ := hq
    exact_mod_cast (by omega : q ≠ 0)
  exact gas_exact (specialize hp hq (div_mul_cancel₀ _ hq0) _ (gas_unit hb))

theorem generic_gas (hb : ∀ n, partition b n = 0 ↔ 2^w+1 ∣ n+1) :
    ∃ bad : Finset ℝ, ∀ η ∉ bad, ExactOrder (gas b η) (2^w) := by
  let P := (gasBlock b).det.map (Int.castRingHom ℝ)
  have hn : P ≠ 0 := by
    intro h
    apply gas_unit hb
    have e : (gasBlock b).det = 0 := by
      apply Polynomial.map_injective (Int.castRingHom ℝ) (by
        intro i j hij; exact Int.cast_injective (α:=ℝ) hij)
      rw [Polynomial.map_zero]
      exact h
    rw [e,map_zero]
  refine ⟨P.roots.toFinset,fun η h => gas_exact ?_⟩
  rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def] at h
  unfold P at h
  rw [eval_map] at h
  exact h

end ParityStrips
