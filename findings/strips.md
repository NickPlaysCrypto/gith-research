# Matchings and transfer matrices

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/dimer-width)

- [Boundary ranks for honeycomb matchings](#honeycomb)
- [A signed trial at bond dimension twelve](#honeycomb-pressure)
- [A width-independent representation costs exponentially](#honeycomb-bond)
- [Two interacting excursions at slope 1/5](#honeycomb-turns)
- [Extrapolation from directional jumps is unstable](#honeycomb-inverse)
- [Bounding a single negative spectral atom](#honeycomb-atom)
- [A half-line operator for directional differences](#honeycomb-operator)
- [Superpolynomial order along widths 3^k−1](#dimer-growth)
- [A lower bound for every positive activity](#dimer-width)
- [Exact orders at unit weight](#dimer-small)
- [When a generic order bound applies](#dimer-generic)
- [When every boundary state is needed](#parity)
- [A lower endpoint for the cubic dimer entropy](#cubic)
- [Check recurrences on a full boundary vector](#boundary-states)

<a id="honeycomb"></a>

## Boundary ranks for honeycomb matchings

**Working paper** · `honeycomb` · [`NPC-MATH-000000031`](../DISCOVERIES.md#npc-math-000000031)

At unit activities on a cylinder of N two-site cells, the preprint derives a divisor formula for the dihedral transfer rank. With its stated boundary weights, recurrence order in half-height matches that rank in finite-field tests for 2 ≤ N ≤ 19. The all-width lower bound is weaker.

[Source or related work](../papers/honeycomb-boundary/honeycomb.pdf) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="honeycomb-pressure"></a>

## A signed trial at bond dimension twelve

**Observation** · `honeycomb-pressure` · [`NPC-MATH-000000032`](../DISCOVERIES.md#npc-math-000000032)

The exact checks put the signed trial lower bound within 6.44 × 10⁻³⁷ nats per vertex of the reference upper endpoint. The replay encloses trial rates and takes the reference as input. The strict gap argument for nonnegative periodic trials has different hypotheses.

[Source or related work](../papers/honeycomb-boundary/supplement)

<a id="honeycomb-bond"></a>

## A width-independent representation costs exponentially

**Working paper** · `honeycomb-bond` · [`NPC-MATH-000000033`](../DISCOVERIES.md#npc-math-000000033)

The boundary after m rows in the honeycomb model needs periodic bond dimension 2^m for exact representation simultaneously at every circumference. Fixing a single circumference changes the question. See the transverse construction in the paper.

[Source or related work](../papers/honeycomb-boundary/honeycomb.tex) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="honeycomb-turns"></a>

## Two interacting excursions at slope 1/5

**Conjecture** · `honeycomb-turns` · [`NPC-MATH-000000034`](../DISCOVERIES.md#npc-math-000000034)

A draft predicts unbounded rank as two excursion heights vary. Finite intervals support rank at least ten. The Toeplitz approximation concerns two excursions. Positive path subclasses alone cannot recover a signed jump.

[Source or related work](../notes/excursions/RANK.md)

<a id="honeycomb-inverse"></a>

## Extrapolation from directional jumps is unstable

**Negative result** · `honeycomb-inverse` · [`NPC-MATH-000000035`](../DISCOVERIES.md#npc-math-000000035)

Two synthetic continuations satisfying 13 interval constraints and the same extra selected value differ by a factor exceeding 357,748 at index 50. A successful prediction at slope 1/13 therefore leaves the underlying signed spectrum ambiguous.

[Source or related work](../formal/lean-methods/H1Methods/InverseSpectral)

<a id="honeycomb-atom"></a>

## Bounding a single negative spectral atom

**Conditional result** · `honeycomb-atom` · [`NPC-MATH-000000036`](../DISCOVERIES.md#npc-math-000000036)

Assuming one negative atom in weight and nonnegative rates, a polynomial-square annihilator restricts its rate to (0.00287, 0.01538) for the fitted data. A support cap of 1/4 is an additional hypothesis for the forecast at slope 1/12.

[Source or related work](../formal/lean-methods/H1Methods/InverseSpectral/Atom.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="honeycomb-operator"></a>

## A half-line operator for directional differences

**Conjecture** · `honeycomb-operator` · [`NPC-MATH-000000037`](../DISCOVERIES.md#npc-math-000000037)

For fixed numerator and excess the draft predicts eventual polynomials on residue classes. The proposed leading operator has diagonal −6,−8,−8,… and unit off-diagonals. Extending the prediction to an unbounded Hankel rank requires an activity exception analysis.

[Source or related work](../notes/fans/SPECTRUM.md)

<a id="dimer-growth"></a>

## Superpolynomial order along widths 3^k−1

**Lean source** · `dimer-growth` · [`NPC-MATH-000000038`](../DISCOVERIES.md#npc-math-000000038)

For shared-vacancy double dimers at any positive ratio of odd integers, including one, the least eventual recurrence order eventually exceeds every prescribed real polynomial along these widths. The Lean development postdates the narrower verification statement in the working paper.

[Source or related work](../formal/dimer-width/DimerParity.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="dimer-width"></a>

## A lower bound for every positive activity

**Lean source** · `dimer-width` · [`NPC-MATH-000000039`](../DISCOVERIES.md#npc-math-000000039)

On a width-w open rectangle, cut imbalance changes by at most one per column. First-arrival masks and a Gram argument force order at least floor(w/2)+1 for every eventual homogeneous constant-coefficient recurrence in length.

[Source or related work](../formal/dimer-width/DimerStrip.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="dimer-small"></a>

## Exact orders at unit weight

**Observation** · `dimer-small` · [`NPC-MATH-000000040`](../DISCOVERIES.md#npc-math-000000040)

Widths one through six give orders 2, 3, 10, 21, 76 and 213 by modular independence and integer annihilation. These small-width computations have different hypotheses from the generic-activity bounds.

[Source or related work](../papers/dimer-width/bilayer.pdf)

<a id="dimer-generic"></a>

## When a generic order bound applies

**Conditional result** · `dimer-generic` · [`NPC-MATH-000000041`](../DISCOVERIES.md#npc-math-000000041)

The quadratic reduction assumes StanleyEven. The exponential reduction additionally requires independent square classes. Separate certificates give generic lower bounds 3, 3, 9, 9 and 19 at widths two through six. The finite exceptional set can depend on width.

[Source or related work](../formal/dimer-width/DimerBounds)

<a id="parity"></a>

## When every boundary state is needed

**Lean source** · `parity` · [`NPC-MATH-000000042`](../DISCOVERIES.md#npc-math-000000042)

For each positive width w a pattern of row labels 1 and 2 gives least eventual recurrence order exactly 2^w for the open monomer–dimer grid. Existence of a pattern leaves the behavior of a prescribed homogeneous labeling separate.

[Source or related work](../formal/parity-strips)

<a id="cubic"></a>

## A lower endpoint for the cubic dimer entropy

**Conditional result** · `cubic` · [`NPC-MATH-000000043`](../DISCOVERIES.md#npc-math-000000043)

The submitted calculation reports 0.4497599113 per vertex. The formal transfer argument uses explicit graph identifications, numerical hypotheses and the entropy limit. Check those inputs separately before using the endpoint. See [the submission](https://github.com/lefttosolve2/open-math-agents/pull/278476).

[Source or related work](../formal/dimer-width/DimerTransfer)

<a id="boundary-states"></a>

## Check recurrences on a full boundary vector

**Reusable method** · `boundary-states` · [`NPC-MATH-000000044`](../DISCOVERIES.md#npc-math-000000044)

The A358696 worked example keeps 20 exposed-row pairing states and tests an order-nine relation on the vector. Before compressing a different strip, compare continuation counts for short prefixes sharing the proposed boundary description.

[Source or related work](https://oeis.org/A358696)
