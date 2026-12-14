# Spectra, inverse problems and physics

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/lean-methods/H1Methods/InverseSpectral)

- [Can a projected information counter reproduce orbital clocks?](#nested)
- [Scalar dilation alone cannot generate angular motion](#dilation)
- [An obstruction to energy quantization by scaling alone](#energy)
- [Curl multiplicities in a finite group model](#curl-table)
- [Extremality and low modes of the Poincaré case](#poincare)
- [A two-sided test of the first positive eigenvalue](#curl-two)
- [Can a signed spectrum recover orientation?](#curl-rigidity)
- [A necessary frequency window](#spin-lower)
- [Is the frequency bound sharp?](#spin-upper)
- [Recovering a matrix with labelled probes](#labelled-traces)
- [Repairing an erased coefficient pair](#reciprocal)
- [Matching input spectra need not fix a product](#virtual)
- [Noncommuting children in a slope tree](#slope-tree)
- [Pair counts can resolve graph collisions](#graphs)
- [Signed closure on a six-site ring](#kagome)
- [Sensitivity in a pyrite comparison](#superconductors)
- [Nested Horizons. Which orbits distinguish hidden layers?](#nested-horizons)
- [Recovering a dimensionless mass from two clock readings](#nested-clock-inverse)

<a id="nested"></a>

## Can a projected information counter reproduce orbital clocks?

**Conjecture** · `nested`

The speculative model encodes orbit orientation and phase in a discrete state. A simple expansion-driven clock predicts additional timing drift that disagrees with the example under fixed corrections and no cancellation. Neither the decoder nor its physical interpretation is established.

[Source or related work](../notes/horizons/README.md)

<a id="dilation"></a>

## Scalar dilation alone cannot generate angular motion

**Lean source** · `dilation`

For differentiable x,y,s, scaling the plane curve (x,y) by s multiplies x y′−y x′ by s². It preserves a zero signed area rate. Identical normalized drifts also cancel in a clock ratio. The calculus does not establish a cosmological or black-hole model.

[Source or related work](../formal/horizons/NH001_Proof.lean) · [Exact file evidence](../earlier.json) by 2026-12-14 16:55:10 UTC

<a id="energy"></a>

## An obstruction to energy quantization by scaling alone

**Lean source** · `energy`

In a real vector space suppose admissible fields are closed under all real scalings, energy is homogeneous of degree two and some admissible field has positive energy. Every positive target energy is then attainable by rescaling. Quantization needs another constraint.

[Source or related work](../formal/sphere/EM000_Proof.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="curl-table"></a>

## Curl multiplicities in a finite group model

**Lean source** · `curl-table`

The formal ADE calculation relates character averages and series coefficients and gives a chiral gap criterion in the stated model. It does not infer an electromagnetic mass or validate a physical interpretation.

[Source or related work](../formal/sphere/EM004a_Proof.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="poincare"></a>

## Extremality and low modes of the Poincaré case

**Lean source** · `poincare`

The assembled quaternion and series development gives exact first scalar and positive curl tables in its ADE family and enumerates Poincaré curl modes through 22. Extending the family requires new geometric input.

[Source or related work](../formal/sphere/EM004b_Proof.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="curl-two"></a>

## A two-sided test of the first positive eigenvalue

**Conjecture** · `curl-two`

With the chosen orientation a binary icosahedral left factor paired with a coprime cyclic right factor is predicted to retain first positive curl eigenvalue 12. Its multiplicity drops from 11 to 1 for nontrivial right factors. The proposal extends beyond the formal table.

[Source or related work](../formal/sphere)

<a id="curl-rigidity"></a>

## Can a signed spectrum recover orientation?

**Conjecture** · `curl-rigidity`

For round spherical three-manifolds of curvature one the draft uses parity, first excess and two pole residues. It proposes oriented rigidity from complete signed nonzero multiplicities. Forgetting multiplicities admits collisions. Analytic inputs and the quotient classification need review.

[Source or related work](../notes/curl/PROOF.md)

<a id="spin-lower"></a>

## A necessary frequency window

**Lean source** · `spin-lower`

For prime order p ≥ 5 in the integer spin model, separating by a prefix of paired counts requires a last frequency at least ⌈(p+3)/4⌉. The order and frequency labels are known. This bound alone gives no sufficiency theorem.

[Source or related work](../formal/lean-methods/H1Methods/InverseSpectral/LowerBound.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="spin-upper"></a>

## Is the frequency bound sharp?

**Conjecture** · `spin-upper`

The candidate cutoff ⌈(p+3)/4⌉ passed exact checks for all 668 primes from 5 through 5003. A universal upper bound is open in this work. Test whether missing labels or an unknown order destroy the separation argument.

[Source or related work](../notes/curl/FRONTIER.md)

<a id="labelled-traces"></a>

## Recovering a matrix with labelled probes

**Lean source** · `labelled-traces`

The trace recovery theorem uses labelled perturbations for symmetric matrices with nonnegative off-diagonal entries. The sign hypothesis removes a square-root ambiguity. Ordinary unlabelled eigenvalues provide less information.

[Source or related work](../formal/lean-methods/H1Methods/InverseSpectral/Trace.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="reciprocal"></a>

## Repairing an erased coefficient pair

**Lean source** · `reciprocal`

The reciprocal polynomial identity supplies a second equation for missing coefficients under the degree and symmetry hypotheses of recover_pair. Check these hypotheses before applying it to corrupted spectra.

[Source or related work](../formal/lean-methods/H1Methods/InverseSpectral/Reciprocal.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="virtual"></a>

## Matching input spectra need not fix a product

**Negative result** · `virtual`

In F₅[t,t⁻¹,e]/(e⁴) tag coefficients by divisibility by powers of e through level four. U = e(1+t) and V = e(1−t) agree at each tag. The t coefficient of U² is 2e² while that of UV vanishes. The example concerns this abstract tag system only.

[Source or related work](../checks.py)

<a id="slope-tree"></a>

## Noncommuting children in a slope tree

**Reusable method** · `slope-tree`

For children (A,AB) and (AB,B) keep a commutator term in the local telescoping rule. Exact matrix tests covered 101 primitive directions. A finite expansion needs a convergence argument before passage to an infinite operator sum.

[Source or related work](../formal/lean-methods)

<a id="graphs"></a>

## Pair counts can resolve graph collisions

**Observation** · `graphs`

In a finite refinement study a linear local count left 15 pairs among 281 four-vertex examples. Counting pairs of witnesses before a local cubic trace separated the examples. This measures compression of labelled information and gives no general graph-isomorphism algorithm.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="kagome"></a>

## Signed closure on a six-site ring

**Observation** · `kagome`

In an ideal ring with unit internal hopping, 32 of 64 signed contact patterns close. Only two also pass the model eigenvalue condition. This adapts a cycle test to a localized wave model. The count alone cannot establish a transition or structural stability.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="superconductors"></a>

## Sensitivity in a pyrite comparison

**Observation** · `superconductors`

In 35 previously scored phases the predicted value for IrS₂ exceeded RhS₂ under eight matched settings. With settings varied separately the gap could shrink to 0.1101 K. These are re-ranked predictions with no experimental or ambient-stability claim.

[Source or related work](https://www.materialscloud.org/)

<a id="nested-horizons"></a>

## Nested Horizons. Which orbits distinguish hidden layers?

**Conditional result** · `nested-horizons`

At fixed exterior and central mass, ordering the enclosed mass throughout a static cluster orders the inner clock rates. Without that ordering, two three-layer examples share the inner rate to numerical precision yet differ by about 3.12 degrees in a crossing orbit.

**Assumptions.** Spherical zero-radial-pressure layers, matched vacuum collar, flat dust plus a cosmological constant, stable test orbits and a specified parent-to-matter map.

**Evidence.** The accompanying simulation solves the field equations and integrates geodesics two ways. Eleven tests cover the examples, including 512 erasure patterns. NickPlaysCrypto developed this with AI assistance. The guide credits the underlying methods.

**Limits.** Synthetic comparison. Ordinary matter with the same stress tensor makes the same predictions. No observation establishes the proposed parent or the microscopic origin of the encoding.

**Reuse.** Use calibrated circular clocks between layers to infer cumulative masses, then test an eccentric passage. A single deep clock can lose that information.

[README.md](../additions/nested-horizons/README.md) · [Replay.md](../additions/nested-horizons/Replay.md) · [Sources.md](../additions/nested-horizons/Sources.md)

<a id="nested-clock-inverse"></a>

## Recovering a dimensionless mass from two clock readings

**Lean source** · `nested-clock-inverse`

For w = c(x − l) and z = c(1 − 3x), the ratio (w + lz)/(z + 3w) equals x. A second pair of lemmas compares the radial lapse gradients for ordered compactness inputs.

**Assumptions.** Real coefficients, nonzero c and 1 − 3l for the inverse. The comparison needs positive radial factors and a positive 1 − 3l for a strict sign.

**Evidence.** Five statements were replayed in Lean 4.33.1, SafeVerify and nanoda. The other two identities cancel a common scale and simplify the outgoing boundary factor.

**Limits.** The formal statements cover algebra and order. The gravitational field, matching and physical measurement assumptions require separate justification.

**Reuse.** Use the same normalization for both clock readings. Degenerate coefficients or unknown radii prevent this simple inversion.

[NH013_Proof.lean](../additions/nested-clock-inverse/NH013_Proof.lean)
