import Policy
namespace GroupCutoff.Strategy.Sparse

-- Each column stores one bit in every 16-bit slot. Two singleton guesses.
example : samples ⟨2,1,0,[]⟩ 2 [65536,1] = true := by decide +kernel
-- Repeated candidate, reversed order, wrong weight, high bit and missed row.
example : samples ⟨2,1,0,[]⟩ 2 [65537,0] = false := by decide +kernel
example : samples ⟨2,1,0,[]⟩ 2 [1,65536] = false := by decide +kernel
example : samples ⟨2,2,0,[]⟩ 2 [65536,1] = false := by decide +kernel
example : samples ⟨2,1,0,[]⟩ 2 [65538,1] = false := by decide +kernel
example : samples ⟨2,1,0,[1]⟩ 2 [65536,1] = false := by decide +kernel

-- Reject an injection collision, a fixed mark in the image and an invalid reserve.
example : embed 2 1 [] ⟨2,1,0,[]⟩ ⟨[],[0,1]⟩ = true := by decide +kernel
example : embed 2 1 [] ⟨2,1,0,[]⟩ ⟨[],[0,0]⟩ = false := by decide +kernel
example : embed 3 2 [] ⟨2,1,0,[]⟩ ⟨[1],[0,1]⟩ = false := by decide +kernel
example : pivot ⟨2,1,1,[3]⟩ ⟨1,0,0,[]⟩ 0 1 ⟨[],[1]⟩ = true := by decide +kernel
example : pivot ⟨2,1,1,[1]⟩ ⟨1,0,0,[]⟩ 0 1 ⟨[],[1]⟩ = false := by decide +kernel

-- A repeated row cannot certify a packing. The split needs both terminal witnesses.
example : vacant (.pack [1,2]) 1 [1,2] 0 = true := by decide +kernel
example : vacant (.pack [1,1]) 1 [1,2] 0 = false := by decide +kernel
example : checkSplit ⟨2,1,1,[]⟩ [] 2 [65536,1] [] = false := by decide +kernel
example : checkStep ⟨2,1,1,[]⟩ [] 1 ⟨0,⟨[],[0]⟩,true,.stop⟩ = false := by decide +kernel

-- A depth-one policy on two items. Flip guesses, erase the budget, omit an input.
example : upper 2 1 1 0 2 [65536,1] (.ask 1 (.guess 0) (.guess 1)) = true := by decide +kernel
example : upper 2 1 1 0 2 [65536,1] (.ask 1 (.guess 1) (.guess 0)) = false := by decide +kernel
example : upper 2 1 0 0 2 [65536,1] (.ask 1 (.guess 0) (.guess 1)) = false := by decide +kernel
example : upper 2 1 1 0 1 [0,1] (.guess 0) = false := by decide +kernel

end GroupCutoff.Strategy.Sparse
