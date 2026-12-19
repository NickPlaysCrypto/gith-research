# Checking the signed partition bounds

All degrees below refer to the product without X⁹. Add nine to compare with [David S. Newman’s problem](https://mathoverflow.net/questions/151173). The question of an infinite flat signing remains open in this work.

| Question | Last example | First obstruction |
| --- | --- | --- |
| Could eight of nine rows follow their initial pattern through the observed degree? | Witness68 | Sharp69 forces a second departure by 69 |
| Could rows 2 through 9 keep their patterns through 52? | CheckEdge and Horizon give a flat product through 82 | Sharp and Horizon force a departure by 52 when flat through 83 |
| Could the first departure in those eight rows occur as late as 52? | CheckWitness and Sharpness give a product flat through 112 | Sharpness rules out anything later for each horizon from 83 through 112 |
| Can the same signs through 60 as that last example be retained? | The example reaches 112 | Transfer rules out 121. The smaller computational cutoff in NPC-MATH-000000103 is separate |

## Source layout

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, pinned in this edition at the repository root. Use separate clean module roots for the two builds. Keep the archive files unchanged. Build in the listed order with each output object at the same module path as its source. Include that root and the pinned Mathlib dependencies on the Lean search path. Replay each module by name with leanchecker. No generated code or search program is needed.

1. For NPC-MATH-000000108 take the six Lean files in additions/signed-two-rows. The order is Cover → Packing69 → Carry69 → TwoRows69 → Witness68 → Sharp69.
2. For NPC-MATH-000000109 through 111 gather the Lean files from additions/signed-horizon-83, additions/signed-seed-121 and additions/signed-certificate-rule. Place ModCut.lean at H1Methods/Search/ModCut.lean and leave the other names at the module root. The order is H1Methods.Search.ModCut → Window → Quick → Prefix → Series → CoverSound → Cases → Coverage → Parity → CheckParity → ParitySound → Linear → Exclude → Sharp → SeedLink → Witness → CheckWitness → Sharpness → CheckEdge → Horizon → FixedParity → Fixed66 → FixedLink → Fixed60 → Transfer → Controls → Question.
3. The five main statements to inspect are SignedCover.sharp_iff, Window.sharp_horizon, Window.sharp_cutoff, Window.mustChange and ModCut.sound. The controls in Controls.lean prove rejection of damaged certificates. Question.lean relates the unshifted conditions to the original shifted series.

## What was checked

All 33 modules were built from source and replayed. The first six were additionally checked together, including the axiom report for 25 declarations. Four false controls failed and a positive control succeeded. For the other 27, the separate axiom audit covered 129 declarations in 24 modules. Three modules contain definitions alone. The reports used only standard Lean axioms. Five input fingerprints and seven regenerated source files matched. The proof of the power series implications is separate from finding the finite examples and certificates.

The series definition follows [Sudharsan Rajendiran’s formal statement](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/statements/mo-151173.lean). The finite witnesses adapt the convolution check in [masmt555’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/reductions/mo-151173.R1.lean#L294-L352) to different sign patterns and horizons. See the [Left to Solve notices](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.19/certificates/NOTICE) and [Apache 2.0 license](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.19/certificates/LICENSE).
