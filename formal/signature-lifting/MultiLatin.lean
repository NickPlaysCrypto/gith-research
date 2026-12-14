import Mathlib.Tactic.LinearCombination

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
namespace MultiLatin

abbrev Table := Fin 4 → Fin 4 → Fin 4 → ℤ

def Lines (x : Table) (m : ℤ) : Prop :=
  (∀ i j, x i j 0 + x i j 1 + x i j 2 + x i j 3 = m) ∧
  (∀ i k, x i 0 k + x i 1 k + x i 2 k + x i 3 k = m) ∧
  (∀ j k, x 0 j k + x 1 j k + x 2 j k + x 3 j k = m)

def Admissible (x : Table) (m : ℤ) : Prop :=
  (∀ i j k, 0 ≤ x i j k) ∧ Lines x m

def Nonseparable (A : Table) (d : ℤ) : Prop :=
  Admissible A d ∧
  ∀ (x : Table) (m : ℤ), (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ A i j k) →
    Lines x m → 0 < m → m < d → False

def A7 (i j k : Fin 4) : ℤ :=
  (([1, 6, 0, 0, 0, 0, 2, 5, 6, 0, 0, 1, 0, 1, 5, 1, 4, 0, 3, 0, 0, 5, 0, 2, 0, 0, 2, 5, 3, 2, 2, 0, 2, 0, 4, 1, 5, 2, 0, 0, 0, 4, 3, 0, 0, 1, 0, 6, 0, 1, 0, 6, 2, 0, 5, 0, 1, 3, 2, 1, 4, 3, 0, 0] : List ℤ)[16 * i.val + 4 * j.val + k.val]?).getD 0

theorem feasible7 : Admissible A7 7 := by unfold Admissible Lines; decide

theorem obstruct7 (x : Table) (m : ℤ) (sub : ∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ A7 i j k)
    (h : Lines x m) : 7 * x 0 0 0 = m := by
  have l0 := h.1 0 0
  have l4 := h.1 1 0
  have l7 := h.1 1 3
  have l9 := h.1 2 1
  have l10 := h.1 2 2
  have l13 := h.1 3 1
  have l15 := h.1 3 3
  have l16 := h.2.1 0 0
  have l20 := h.2.1 1 0
  have l21 := h.2.1 1 1
  have l22 := h.2.1 1 2
  have l24 := h.2.1 2 0
  have l26 := h.2.1 2 2
  have l28 := h.2.1 3 0
  have l29 := h.2.1 3 1
  have l30 := h.2.1 3 2
  have l32 := h.2.2 0 0
  have l33 := h.2.2 0 1
  have l34 := h.2.2 0 2
  have l36 := h.2.2 1 0
  have l37 := h.2.2 1 1
  have l40 := h.2.2 2 0
  have l41 := h.2.2 2 1
  have l42 := h.2.2 2 2
  have z2 : x 0 0 2 = 0 := le_antisymm (sub 0 0 2).2 (sub 0 0 2).1
  have z3 : x 0 0 3 = 0 := le_antisymm (sub 0 0 3).2 (sub 0 0 3).1
  have z4 : x 0 1 0 = 0 := le_antisymm (sub 0 1 0).2 (sub 0 1 0).1
  have z5 : x 0 1 1 = 0 := le_antisymm (sub 0 1 1).2 (sub 0 1 1).1
  have z9 : x 0 2 1 = 0 := le_antisymm (sub 0 2 1).2 (sub 0 2 1).1
  have z10 : x 0 2 2 = 0 := le_antisymm (sub 0 2 2).2 (sub 0 2 2).1
  have z12 : x 0 3 0 = 0 := le_antisymm (sub 0 3 0).2 (sub 0 3 0).1
  have z17 : x 1 0 1 = 0 := le_antisymm (sub 1 0 1).2 (sub 1 0 1).1
  have z19 : x 1 0 3 = 0 := le_antisymm (sub 1 0 3).2 (sub 1 0 3).1
  have z20 : x 1 1 0 = 0 := le_antisymm (sub 1 1 0).2 (sub 1 1 0).1
  have z22 : x 1 1 2 = 0 := le_antisymm (sub 1 1 2).2 (sub 1 1 2).1
  have z24 : x 1 2 0 = 0 := le_antisymm (sub 1 2 0).2 (sub 1 2 0).1
  have z25 : x 1 2 1 = 0 := le_antisymm (sub 1 2 1).2 (sub 1 2 1).1
  have z31 : x 1 3 3 = 0 := le_antisymm (sub 1 3 3).2 (sub 1 3 3).1
  have z33 : x 2 0 1 = 0 := le_antisymm (sub 2 0 1).2 (sub 2 0 1).1
  have z38 : x 2 1 2 = 0 := le_antisymm (sub 2 1 2).2 (sub 2 1 2).1
  have z39 : x 2 1 3 = 0 := le_antisymm (sub 2 1 3).2 (sub 2 1 3).1
  have z40 : x 2 2 0 = 0 := le_antisymm (sub 2 2 0).2 (sub 2 2 0).1
  have z43 : x 2 2 3 = 0 := le_antisymm (sub 2 2 3).2 (sub 2 2 3).1
  have z44 : x 2 3 0 = 0 := le_antisymm (sub 2 3 0).2 (sub 2 3 0).1
  have z46 : x 2 3 2 = 0 := le_antisymm (sub 2 3 2).2 (sub 2 3 2).1
  have z48 : x 3 0 0 = 0 := le_antisymm (sub 3 0 0).2 (sub 3 0 0).1
  have z50 : x 3 0 2 = 0 := le_antisymm (sub 3 0 2).2 (sub 3 0 2).1
  have z53 : x 3 1 1 = 0 := le_antisymm (sub 3 1 1).2 (sub 3 1 1).1
  have z55 : x 3 1 3 = 0 := le_antisymm (sub 3 1 3).2 (sub 3 1 3).1
  have z62 : x 3 3 2 = 0 := le_antisymm (sub 3 3 2).2 (sub 3 3 2).1
  have z63 : x 3 3 3 = 0 := le_antisymm (sub 3 3 3).2 (sub 3 3 3).1
  linear_combination 3 * l0 - 3 * l4 - 2 * l7 + 2 * l9 + 3 * l10 - 2 * l13 - 3 * l15 + 3 * l16 + 2 * l20 + 2 * l21 + 2 * l22 - l24 - l26 + 3 * l28 + 3 * l29 + 2 * l30 + l32 - 3 * l33 + l34 - l36 - 2 * l37 - 3 * l40 - 3 * l41 - 2 * l42 - 4 * z2 - 3 * z3 - 2 * z4 + 2 * z5 + 3 * z9 + 2 * z10 - 3 * z12 + 4 * z17 + 3 * z19 - z20 - 2 * z22 + z24 + z25 + 2 * z31 + 3 * z33 - z38 - 2 * z39 + z40 - 3 * z43 + z44 + z46 - 4 * z48 - 3 * z50 + z53 + 2 * z55 + z62 + 3 * z63

theorem witness7 : Nonseparable A7 7 := by
  refine ⟨feasible7, ?_⟩
  intro x m sub h hm lt
  have := obstruct7 x m sub h
  omega

def A8 (i j k : Fin 4) : ℤ :=
  (([5, 3, 0, 0, 0, 5, 2, 1, 3, 0, 0, 5, 0, 0, 6, 2, 1, 0, 6, 1, 0, 1, 0, 7, 5, 3, 0, 0, 2, 4, 2, 0, 2, 0, 2, 4, 6, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 4, 0, 5, 0, 3, 2, 0, 6, 0, 0, 3, 2, 3, 6, 0, 0, 2] : List ℤ)[16 * i.val + 4 * j.val + k.val]?).getD 0

theorem feasible8 : Admissible A8 8 := by unfold Admissible Lines; decide

theorem obstruct8 (x : Table) (m : ℤ) (sub : ∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ A8 i j k)
    (h : Lines x m) : 8 * x 1 1 1 = m := by
  have l0 := h.1 0 0
  have l6 := h.1 1 2
  have l7 := h.1 1 3
  have l9 := h.1 2 1
  have l10 := h.1 2 2
  have l13 := h.1 3 1
  have l16 := h.2.1 0 0
  have l17 := h.2.1 0 1
  have l20 := h.2.1 1 0
  have l21 := h.2.1 1 1
  have l22 := h.2.1 1 2
  have l24 := h.2.1 2 0
  have l26 := h.2.1 2 2
  have l29 := h.2.1 3 1
  have l30 := h.2.1 3 2
  have l32 := h.2.2 0 0
  have l33 := h.2.2 0 1
  have l34 := h.2.2 0 2
  have l36 := h.2.2 1 0
  have l37 := h.2.2 1 1
  have l40 := h.2.2 2 0
  have l41 := h.2.2 2 1
  have l42 := h.2.2 2 2
  have z2 : x 0 0 2 = 0 := le_antisymm (sub 0 0 2).2 (sub 0 0 2).1
  have z3 : x 0 0 3 = 0 := le_antisymm (sub 0 0 3).2 (sub 0 0 3).1
  have z4 : x 0 1 0 = 0 := le_antisymm (sub 0 1 0).2 (sub 0 1 0).1
  have z9 : x 0 2 1 = 0 := le_antisymm (sub 0 2 1).2 (sub 0 2 1).1
  have z10 : x 0 2 2 = 0 := le_antisymm (sub 0 2 2).2 (sub 0 2 2).1
  have z12 : x 0 3 0 = 0 := le_antisymm (sub 0 3 0).2 (sub 0 3 0).1
  have z13 : x 0 3 1 = 0 := le_antisymm (sub 0 3 1).2 (sub 0 3 1).1
  have z17 : x 1 0 1 = 0 := le_antisymm (sub 1 0 1).2 (sub 1 0 1).1
  have z20 : x 1 1 0 = 0 := le_antisymm (sub 1 1 0).2 (sub 1 1 0).1
  have z22 : x 1 1 2 = 0 := le_antisymm (sub 1 1 2).2 (sub 1 1 2).1
  have z26 : x 1 2 2 = 0 := le_antisymm (sub 1 2 2).2 (sub 1 2 2).1
  have z27 : x 1 2 3 = 0 := le_antisymm (sub 1 2 3).2 (sub 1 2 3).1
  have z31 : x 1 3 3 = 0 := le_antisymm (sub 1 3 3).2 (sub 1 3 3).1
  have z33 : x 2 0 1 = 0 := le_antisymm (sub 2 0 1).2 (sub 2 0 1).1
  have z38 : x 2 1 2 = 0 := le_antisymm (sub 2 1 2).2 (sub 2 1 2).1
  have z39 : x 2 1 3 = 0 := le_antisymm (sub 2 1 3).2 (sub 2 1 3).1
  have z40 : x 2 2 0 = 0 := le_antisymm (sub 2 2 0).2 (sub 2 2 0).1
  have z43 : x 2 2 3 = 0 := le_antisymm (sub 2 2 3).2 (sub 2 2 3).1
  have z44 : x 2 3 0 = 0 := le_antisymm (sub 2 3 0).2 (sub 2 3 0).1
  have z46 : x 2 3 2 = 0 := le_antisymm (sub 2 3 2).2 (sub 2 3 2).1
  have z48 : x 3 0 0 = 0 := le_antisymm (sub 3 0 0).2 (sub 3 0 0).1
  have z50 : x 3 0 2 = 0 := le_antisymm (sub 3 0 2).2 (sub 3 0 2).1
  have z53 : x 3 1 1 = 0 := le_antisymm (sub 3 1 1).2 (sub 3 1 1).1
  have z55 : x 3 1 3 = 0 := le_antisymm (sub 3 1 3).2 (sub 3 1 3).1
  have z56 : x 3 2 0 = 0 := le_antisymm (sub 3 2 0).2 (sub 3 2 0).1
  have z61 : x 3 3 1 = 0 := le_antisymm (sub 3 3 1).2 (sub 3 3 1).1
  have z62 : x 3 3 2 = 0 := le_antisymm (sub 3 3 2).2 (sub 3 3 2).1
  linear_combination 4 * l0 - 4 * l6 - 3 * l7 - 5 * l9 - l10 - 2 * l13 - l16 - 5 * l17 + 3 * l20 + 3 * l21 + 3 * l22 + 3 * l24 + 3 * l26 - l29 + 2 * l30 - 3 * l32 + l33 - 3 * l34 + 2 * l36 + 5 * l37 + l40 + l41 - 2 * l42 - z2 - 4 * z3 - z4 + 4 * z9 + 2 * z10 + z12 + 5 * z13 - 4 * z17 - 5 * z20 - 3 * z22 + 3 * z26 + 4 * z27 + 3 * z31 - z33 + 2 * z38 + 5 * z39 - 3 * z40 + z43 - 3 * z44 - 3 * z46 + 3 * z48 + z50 - 2 * z53 + 2 * z55 - z56 + z61 - 2 * z62

theorem witness8 : Nonseparable A8 8 := by
  refine ⟨feasible8, ?_⟩
  intro x m sub h hm lt
  have := obstruct8 x m sub h
  omega

end MultiLatin
