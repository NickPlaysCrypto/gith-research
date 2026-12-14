import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Two ways to factor determinants of Kronecker sums.
Motivated by OpenAI, *Catalan's constant is irrational* (O010),
§4.3, equations (59)–(60), and the companion Lean file
`OAI/NumberTheory/Catalan/Determinants/PalindromicOriginalDeterminantFactorization.lean`.

For paired indices the triangular proof needs no division by two.
The reduction map below must be a ring homomorphism on the entries'
coefficient ring, e.g. integers after clearing denominators.
-/

namespace H1Methods.Blocks

open Matrix
open scoped Kronecker

variable {κ ι n R : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] [CommRing R]

/-- A shear triangularizes the paired blocks even in characteristic two.
No commutation between A and B is necessary. -/
theorem det_mirror (A B : Matrix n n R) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  let J : Matrix (n ⊕ n) (n ⊕ n) R := fromBlocks 1 0 1 1
  have hJ : J.det = 1 := by
    simp only [J, det_fromBlocks_zero₁₂, det_one, mul_one]
  have he : fromBlocks A B B A * J = J * fromBlocks (A + B) B 0 (A - B) := by
    simp [J, fromBlocks_multiply, add_comm B A]
  have h := congrArg Matrix.det he
  rwa [det_mul, det_mul, hJ, mul_one, one_mul, det_fromBlocks_zero₂₁] at h

/-- Group a sum-indexed Kronecker factor by the two parts of its index set.
The simultaneous row and column reindexing introduces no sign. -/
theorem det_split (A : Matrix κ κ R) (B : Matrix κ ι R) (C : Matrix ι κ R)
    (D : Matrix ι ι R) (P Q : Matrix n n R) :
    ((1 : Matrix (κ ⊕ ι) (κ ⊕ ι) R) ⊗ₖ P + (fromBlocks A B C D) ⊗ₖ Q).det =
      (fromBlocks ((1 : Matrix κ κ R) ⊗ₖ P + A ⊗ₖ Q) (B ⊗ₖ Q) (C ⊗ₖ Q)
        ((1 : Matrix ι ι R) ⊗ₖ P + D ⊗ₖ Q)).det := by
  let e := Equiv.sumProdDistrib κ ι n
  rw [← det_submatrix_equiv_self e.symm]
  congr 1
  ext a b
  rcases a with ⟨i,r⟩ | ⟨i,r⟩ <;> rcases b with ⟨j,c⟩ | ⟨j,c⟩ <;>
    simp [e, one_apply]

/-- Zero on the κ coordinates and an exchange of two copies of ι. -/
def pairedSwap (κ ι R : Type*) [DecidableEq ι] [CommRing R] :
    Matrix (κ ⊕ (ι ⊕ ι)) (κ ⊕ (ι ⊕ ι)) R :=
  fromBlocks 0 0 0 (fromBlocks 0 1 1 0)

/-- Three fixed determinants for arbitrarily many inactive indices and pairs. -/
theorem det_paired (κ ι : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (P Q : Matrix n n R) :
    ((1 : Matrix (κ ⊕ (ι ⊕ ι)) (κ ⊕ (ι ⊕ ι)) R) ⊗ₖ P + (pairedSwap κ ι R) ⊗ₖ Q).det =
      P.det ^ Fintype.card κ * ((P + Q).det ^ Fintype.card ι * (P - Q).det ^ Fintype.card ι) := by
  unfold pairedSwap
  rw [det_split, zero_kronecker, zero_kronecker, zero_kronecker, add_zero,
    det_fromBlocks_zero₂₁, det_split, zero_kronecker, add_zero, det_mirror]
  have hs : (1 : Matrix ι ι R) ⊗ₖ P - (1 : Matrix ι ι R) ⊗ₖ Q =
      (1 : Matrix ι ι R) ⊗ₖ (P - Q) := by
    ext ⟨i,r⟩ ⟨j,c⟩
    simp [mul_sub]
  rw [← kronecker_add, hs]
  simp only [det_kronecker, det_one, one_pow, one_mul]

/-- Factor a transition matrix on the right. It can be singular. -/
theorem det_transition (T S : Matrix ι ι R) (P Q : Matrix n n R) :
    (T ⊗ₖ P + (S * T) ⊗ₖ Q).det =
      T.det ^ Fintype.card n * ((1 : Matrix ι ι R) ⊗ₖ P + S ⊗ₖ Q).det := by
  have h : T ⊗ₖ P + (S * T) ⊗ₖ Q =
      ((1 : Matrix ι ι R) ⊗ₖ P + S ⊗ₖ Q) * (T ⊗ₖ (1 : Matrix n n R)) := by
    rw [Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one]
  rw [h, det_mul, det_kronecker, det_one, one_pow, mul_one, mul_comm]

/-- The analogue of (60) in paired order. Use κ = Unit for a single zero
slot and ι = Fin ((p-1)/2) for the pairs of nonzero residues at an odd prime. -/
theorem det_paired_transition
    (T : Matrix (κ ⊕ (ι ⊕ ι)) (κ ⊕ (ι ⊕ ι)) R) (P Q : Matrix n n R) :
    (T ⊗ₖ P + (pairedSwap κ ι R * T) ⊗ₖ Q).det =
      T.det ^ Fintype.card n *
        (P.det ^ Fintype.card κ * ((P + Q).det ^ Fintype.card ι * (P - Q).det ^ Fintype.card ι)) := by
  rw [det_transition, det_paired]

/-- A general diagonal pencil factors into one block per joint eigenvalue. -/
theorem det_diagonal_pencil (a b : ι → R) (P Q : Matrix n n R) :
    ((diagonal a) ⊗ₖ P + (diagonal b) ⊗ₖ Q).det = ∏ j, (a j • P + b j • Q).det := by
  have h : (diagonal a) ⊗ₖ P + (diagonal b) ⊗ₖ Q =
      (blockDiagonal (fun j => a j • P + b j • Q)).submatrix
        (Equiv.prodComm ι n) (Equiv.prodComm ι n) := by
    ext ⟨i,r⟩ ⟨j,c⟩
    by_cases hij : i = j
    · subst j
      simp [blockDiagonal_apply, smul_eq_mul]
    · simp [blockDiagonal_apply, hij]
  rw [h, det_submatrix_equiv_self, det_blockDiagonal]

/-- Only the two outer factors undergo a common similarity.
The inner blocks need no simultaneous diagonalization. -/
theorem det_simultaneous (A B U V : Matrix ι ι R) (P Q : Matrix n n R)
    (a b : ι → R) (huv : U * V = 1)
    (ha : U * A * V = diagonal a) (hb : U * B * V = diagonal b) :
    (A ⊗ₖ P + B ⊗ₖ Q).det = ∏ j, (a j • P + b j • Q).det := by
  let L := U ⊗ₖ (1 : Matrix n n R)
  let M := V ⊗ₖ (1 : Matrix n n R)
  have hinv : L * M = 1 := by
    unfold L M
    rw [← mul_kronecker_mul, huv, Matrix.mul_one, one_kronecker_one]
  have hs : L * (A ⊗ₖ P + B ⊗ₖ Q) * M = (diagonal a) ⊗ₖ P + (diagonal b) ⊗ₖ Q := by
    simp only [L, M, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ha, hb]
  rw [← det_diagonal_pencil, ← hs, det_mul, det_mul, mul_right_comm, ← det_mul,
    hinv, det_one, one_mul]

section Reduction

variable {S K : Type*} [CommRing S] [CommRing K]

/-- A nonzero determinant in the image certifies nonvanishing before reduction. -/
theorem det_ne_zero_of_map (f : R →+* S) (M : Matrix n n R)
    (h : (f.mapMatrix M).det ≠ 0) : M.det ≠ 0 := by
  intro hz
  exact h (by rw [← f.map_det, hz, map_zero])

/-- Clear denominators in an auxiliary ring R, reduce via f and embed via j.
Only j is required to be injective. No map from the fraction field to a
residue field is assumed. -/
theorem det_ne_zero_of_scaled_lift (f : R →+* S) (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix n n R) (L : Matrix n n K) (c : K)
    (hlift : j.mapMatrix M = c • L) (h : (f.mapMatrix M).det ≠ 0) :
    L.det ≠ 0 := by
  intro hz
  apply det_ne_zero_of_map f M h
  apply hj
  rw [j.map_det, hlift, det_smul, hz, mul_zero, map_zero]

/-- In a domain a growing paired determinant needs only four nonvanishing
tests, three on the fixed blocks and one on the transition. -/
theorem det_ne_zero_of_paired_reduction [IsDomain S] (f : R →+* S)
    (M : Matrix ((κ ⊕ (ι ⊕ ι)) × n) ((κ ⊕ (ι ⊕ ι)) × n) R)
    (T : Matrix (κ ⊕ (ι ⊕ ι)) (κ ⊕ (ι ⊕ ι)) S) (P Q : Matrix n n S)
    (h : f.mapMatrix M = T ⊗ₖ P + (pairedSwap κ ι S * T) ⊗ₖ Q)
    (ht : T.det ≠ 0) (h₀ : P.det ≠ 0) (h₁ : (P + Q).det ≠ 0)
    (h₂ : (P - Q).det ≠ 0) : M.det ≠ 0 := by
  apply det_ne_zero_of_map f
  rw [h, det_paired_transition]
  exact mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero (pow_ne_zero _ h₀)
    (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)))

end Reduction

/-- Certificates can use different row and column orders, unlike a signed
determinant formula. -/
theorem det_ne_zero_of_reordering (M : Matrix n n R) (r c : ι ≃ n)
    (h : (M.submatrix r c).det ≠ 0) : M.det ≠ 0 := by
  have he : c = r.trans (r.symm.trans c) := by ext; simp
  rw [he] at h
  change ((M.submatrix id (r.symm.trans c)).submatrix r r).det ≠ 0 at h
  rw [det_submatrix_equiv_self, det_permute'] at h
  exact fun hz => h (by rw [hz, mul_zero])

/-- Put 0 first, followed by 1 through k, then their negatives modulo 2k+1. -/
noncomputable def oddOrder (k : ℕ) :
    Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) := by
  let f : Unit ⊕ (Fin k ⊕ Fin k) → Fin (2 * k + 1)
    | .inl _ => ⟨0, by omega⟩
    | .inr (.inl i) => ⟨i.val + 1, by omega⟩
    | .inr (.inr i) => ⟨2 * k - i.val, by omega⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro (a | i | i) (b | j | j) h <;>
      simp [f, Fin.ext_iff] at h ⊢ <;> omega
  · simp
    omega

/-- The zero row and column are inactive. Each other row i picks column 2k+1-i. -/
def reflection (k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R :=
  Matrix.of fun i j => if i.val + j.val = 2 * k + 1 then 1 else 0

theorem reflection_paired (k : ℕ) :
    (reflection k R).submatrix (oddOrder k) (oddOrder k) =
      pairedSwap Unit (Fin k) R := by
  ext i j
  rcases i with a | i | i <;> rcases j with b | j | j <;>
    simp [reflection, oddOrder, Equiv.ofBijective, pairedSwap, one_apply, Fin.ext_iff] <;>
    first | (intro h; omega) | (split_ifs <;> first | rfl | omega)

/-- Formula (60) for every odd outer size and every inner size.
No prime hypothesis enters this algebraic reduction. -/
theorem det_palindromic (k : ℕ) (T : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R)
    (P Q : Matrix n n R) :
    (T ⊗ₖ P + (reflection k R * T) ⊗ₖ Q).det =
      T.det ^ Fintype.card n * (P.det * ((P + Q).det ^ k * (P - Q).det ^ k)) := by
  let e := oddOrder k
  rw [det_transition]
  have h : (((1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R) ⊗ₖ P +
      reflection k R ⊗ₖ Q).submatrix (e.prodCongr (Equiv.refl n)) (e.prodCongr (Equiv.refl n))) =
      (1 : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) R) ⊗ₖ P +
        (pairedSwap Unit (Fin k) R) ⊗ₖ Q := by
    rw [← reflection_paired]
    ext ⟨i,r⟩ ⟨j,c⟩
    simp [e, one_apply]
  rw [← det_submatrix_equiv_self (e.prodCongr (Equiv.refl n)), h, det_paired]
  simp

/-- Certify a determinant over K by reducing a scaled lift over R to
a domain S. The two orders can differ, so the result asserts nonvanishing
without fixing a sign. The caller supplies the residue identity and tests. -/
theorem det_ne_zero_of_palindromic_certificate {S K : Type*} [CommRing S] [IsDomain S]
    [CommRing K] (f : R →+* S) (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix ι ι R) (L : Matrix ι ι K) (c : K) (hlift : j.mapMatrix M = c • L)
    (k : ℕ) (rows cols : Fin (2 * k + 1) × n ≃ ι)
    (T : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) S) (P Q : Matrix n n S)
    (h : (f.mapMatrix M).submatrix rows cols = T ⊗ₖ P + (reflection k S * T) ⊗ₖ Q)
    (ht : T.det ≠ 0) (h₀ : P.det ≠ 0) (h₁ : (P + Q).det ≠ 0) (h₂ : (P - Q).det ≠ 0) :
    L.det ≠ 0 := by
  apply det_ne_zero_of_scaled_lift f j hj M L c hlift
  apply det_ne_zero_of_reordering _ rows cols
  rw [h, det_palindromic]
  exact mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero h₀
    (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)))

end H1Methods.Blocks
