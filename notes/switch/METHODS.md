# Reusable mathematical methods

The listed Lean files use namespaces under Switch. See README for validation scope.

| Category | Method and location | When it helps | Essential limit |
|---|---|---|---|
| Group theory | [HardFamily](../../formal/signature-lifting-switch-review/HardFamily.lean), [Contractible](../../formal/signature-lifting-switch-review/Contractible.lean) | Realize a faithful copy, a commuting copy and a diagonal copy by shear and exchange. | The input still needs the hard word source and the specified order property. |
| Obstructions | [HardBridge.faceRuleIff](../../formal/signature-lifting-switch-review/HardBridge.lean) | Turn universal finite flatness of a path rule into a factorization through a free group by residual finiteness. | A fixed rule across degrees is essential. |
| Finite approximation | [SeedTransfer.threeProducts](../../formal/signature-lifting-switch-review/SeedTransfer.lean) | Replace inverse-letter bookkeeping by three oriented products for an alternating rectangle. | The geometric witness and quantitative inequality are separate hypotheses. |
| Word control | [Tagged](../../formal/signature-lifting-switch-review/Tagged.lean), [Assembly.window](../../formal/signature-lifting-switch-review/Assembly.lean) | Insert cancelling tags and compare three bounded paths for every long prefix using a full-group identity. | Keep the unreduced positions. The marker cannot simply be declared trivial in the full group. |
| Quantitative presentations | [Preparation.stripJoined](../../formal/signature-lifting-switch-review/Preparation.lean), [Preparation.deriveFromRows](../../formal/signature-lifting-switch-review/Preparation.lean) | Remove internal corrections by conjugating their inverses. Apply fixed-relator estimates without the long relation. | Requires the indicated literal cycle traces. |
| Incidence geometry | [Compiler](../../formal/signature-lifting-switch-review/Compiler.lean), [Incidence](../../formal/signature-lifting-switch-review/Incidence.lean) | Transport two-color values along short components and reconstruct the original edge labels. | Check all source and target orientations, including the reversed Y port. |
| Reconstruction | [Routing](../../formal/signature-lifting-switch-review/Routing.lean), [Lipschitz](../../formal/signature-lifting-switch-review/Lipschitz.lean) | Certify short surviving prefixes with local stack operations. Improve edge sensitivity by retaining a common spoke. | The stack cap and cycle coverage are inputs. |
| Disk fillings | [DiskGeometry](../../formal/signature-lifting-switch-review/DiskGeometry.lean), [Gluing](../../formal/signature-lifting-switch-review/Gluing.lean) | Gauge on the outer path and radial tree, then control the closing seam by an alternating ear recursion. | Use unfolded visits. The quotient needs a separate flag and gluing argument. |
| Lipschitz estimates | [DiskLip.zoneBound](../../formal/signature-lifting-switch-review/DiskLip.lean), [DiskLip.panelClose](../../formal/signature-lifting-switch-review/DiskLip.lean) | Factor each prefix into one of two common leading terms and a short tail. Equal leading terms cancel in ratios. | An arbitrary short walk need not admit this factorization. |
| Sharpness | Witness and proof | Use independent disjoint transpositions on distinct read edges, then one extra pair on an unread target to attain the displacement ratio. | Inspect the actual support after free reduction. This proves sharpness only for that rule. |
| Metric compression | [DiskGeometry.compress](../../formal/signature-lifting-switch-review/DiskGeometry.lean), [Code](../../formal/signature-lifting-switch-review/Code.lean) | Split homogeneous columns, apply four squares for exact products, then weighted collision counting for selective low-dimensional packing. | The second step changes unprotected distances. It needs separation margins and a bounded conflict coloring. |

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
