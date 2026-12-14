import Low
import PartM2_0
import PartM2_1
import PartM2_2
import PartM2_3
import PartM2_4
import PartM3_1
import PartM3_2
import PartM3_3
import PartM3_4
import PartM3_5
import PartM3_6

open Finset
namespace OMA.Finite542Modular
theorem main_H1 : OMA.R_Erdos542_erdos_542_variants_only_two_R3.H1 := by
  intro n A hn12 hn250 hA
  by_cases h1 : 1 ∈ A
  · exact one_mem_case hA h1
  have hA2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    have ha1 := (mem_Icc.mp (hA.1 ha)).1
    have hne : a ≠ 1 := fun eq => h1 (eq ▸ ha)
    omega
  by_cases h1007 : n ≤ 1007
  · exact verified_through_1007 hn12 h1007 hA
  by_cases hsmall28 : ∃ a ∈ A, 2 ≤ a ∧ a ≤ 28
  · by_cases h5500 : n ≤ 5500
    · exact bound_M2_0 (by omega) h5500 hA hsmall28
    · exact bound_M2_1 n A (by omega) hA hsmall28
  have hA29 : ∀ a ∈ A, 29 ≤ a := by
    intro a ha; have := hA2 a ha; by_contra hlt; exact hsmall28 ⟨a, ha, by omega, by omega⟩
  by_cases h2500 : n ≤ 2500
  · exact bound_M3_1 (by omega) h2500 hA hA29
  by_cases h6400 : n ≤ 6400
  · exact bound_M3_2 (by omega) h6400 hA hA29
  by_cases h15625 : n ≤ 15625
  · exact bound_M3_3 (by omega) h15625 hA hA29
  by_cases h62500 : n ≤ 62500
  · by_cases hsmall80 : ∃ a ∈ A, 29 ≤ a ∧ a ≤ 80
    · exact bound_M2_2 n A (by omega) hA hsmall80
    · have hA81 : ∀ a ∈ A, 81 ≤ a := by
        intro a ha; have := hA29 a ha; by_contra hlt; exact hsmall80 ⟨a, ha, by omega, by omega⟩
      exact bound_M3_4 (by omega) h62500 hA hA81
  by_cases h100000 : n ≤ 100000
  · by_cases hsmall125 : ∃ a ∈ A, 29 ≤ a ∧ a ≤ 125
    · exact bound_M2_3 n A (by omega) hA hsmall125
    · have hA126 : ∀ a ∈ A, 126 ≤ a := by
        intro a ha; have := hA29 a ha; by_contra hlt; exact hsmall125 ⟨a, ha, by omega, by omega⟩
      exact bound_M3_5 (by omega) h100000 hA hA126
  by_cases hsmall200 : ∃ a ∈ A, 29 ≤ a ∧ a ≤ 200
  · exact bound_M2_4 n A (by omega) hA hsmall200
  · have hA201 : ∀ a ∈ A, 201 ≤ a := by
      intro a ha; have := hA29 a ha; by_contra hlt; exact hsmall200 ⟨a, ha, by omega, by omega⟩
    exact bound_M3_6 (by omega) hn250 hA hA201

end OMA.Finite542Modular

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3.H1 := OMA.Finite542Modular.main_H1
#print axioms OMA.solution
