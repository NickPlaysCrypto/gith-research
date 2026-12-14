# Adaptive queries and combinatorics

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/testing-hhw-global-invariant)

- [An inclusive bound for adaptive group testing](#cutoff)
- [Count replacements on one actual path](#charge)
- [One live reserve site can survive a reduction](#stopping)
- [Disjoint triples evade a local obstruction](#escape)
- [One-sided certificates for a hard branch](#sparse)
- [Exact costs under a fresh-triple restriction](#scan)
- [Five fresh triples anywhere force 23 tests](#fresh)
- [Moving a fresh query to the start](#fresh-exchange)
- [Compress a search with triangles and squares](#cycles)
- [When testing singletons is optimal](#singleton)
- [A 948-crossing witness](#tanglegram)
- [A finite flat signed partition product](#prefix)
- [Early deviation is necessary](#deviation)
- [Odd periodic tails are impossible](#odd-tails)
- [Hadamard designs as determinant radices](#determinants)
- [Free reversal and rotation versus paid generators](#sorting)
- [Repeating a seven-element drop](#goh)
- [A different phase can witness each prime](#period)
- [Eliminate a parity constraint by toggling an endpoint](#free-end)

<a id="cutoff"></a>

## An inclusive bound for adaptive group testing

**Lean source** · `cutoff`

With exactly d marked sites out of n, each paid pool reports whether it meets the marked set. For 0 < d < n and 97n ≤ 262d, the reported optimal worst-case cost is n−1. The inclusive boundary matters at (97,262). The unrestricted Hu–Hwang–Wang conjecture remains open in this work.

[Source or related work](../certificates/cutoff/Inclusive262.lean)

<a id="charge"></a>

## Count replacements on one actual path

**Reusable method** · `charge`

If nearest single and multiple cases require k ≥ 2 replacements, the exchange bound forces at least 2k later positive pools under its hypotheses. Charging incompatible paths together can overstate the bound. A continuation version charges extra siblings.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="stopping"></a>

## One live reserve site can survive a reduction

**Lean source** · `stopping`

For a selected block P retain a site y if each positive row touching P hits P ∪ {y} at least twice. The transfer preserves a useful continuation. A 119-input example has exact depth eight.

[Source or related work](../formal/testing-stopping)

<a id="escape"></a>

## Disjoint triples evade a local obstruction

**Negative result** · `escape`

Under the smaller-row assumptions a short tree forces many large positive pools on a common input. Disjoint triples escape the simple mixed-coloring test. Stronger restrictions on overlaps are necessary for this proof route.

[Source or related work](../formal/testing-escape)

<a id="sparse"></a>

## One-sided certificates for a hard branch

**Reusable method** · `sparse`

Pack candidate columns with guard bits and order them lexicographically. Overflow can rule out every extension. An embedded subset suffices for a lower bound on the hard child. An upper policy needs complete coverage.

[Source or related work](../formal/testing-sparse)

<a id="scan"></a>

## Exact costs under a fresh-triple restriction

**Reported result** · `scan`

On 3d+2 sites with one given positive triple and 2 ≤ d ≤ 8, requiring the first d−1 paid tests to be fresh triples gives reported optimum 3d−1. The included checker components omit the generated policy and search tables.

[Source or related work](../formal/testing-joint)

<a id="fresh"></a>

## Five fresh triples anywhere force 23 tests

**Reported result** · `fresh`

With eight marks on 26 sites and one free positive triple B, require every valid run to use at least five triples disjoint from B and all earlier tests. The reported optimum is 23. Earlier six-triple and initial-prefix conditions were stronger. The exhaustive graph certificate is outside this edition.

[Source or related work](../formal/testing-sparse)

<a id="fresh-exchange"></a>

## Moving a fresh query to the start

**Reusable method** · `fresh-exchange`

Align unused labels by branchwise permutations. A common fresh query can then be moved ahead of the previous test without raising the height bound. Empty branches can borrow a sibling continuation. The quota must hold on every valid input.

[Source or related work](../formal/testing-joint)

<a id="cycles"></a>

## Compress a search with triangles and squares

**Observation** · `cycles`

A direct subset replay found 559 local alternatives on a 26,174-node graph. Two cycle types account for 129 of the 131 extra projected removals beyond the four-comparison rule. A projection is insufficient to claim the cost of a rebuilt checker.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="singleton"></a>

## When testing singletons is optimal

**Reported result** · `singleton`

When distinct possible healthy sets meet in at most one item, vertex deletion yields an optimal singleton strategy. Two seven-item examples at five positives agree on counts and labelled singleton splits but require four versus three tests. The sparse intersection hypothesis is essential.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="tanglegram"></a>

## A 948-crossing witness

**Reported result** · `tanglegram`

An exact lower bound and an attaining layout give a reported minimum of 948 for one specified tanglegram. This is an instance result. It does not settle the general extremal problem.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="prefix"></a>

## A finite flat signed partition product

**Lean source** · `prefix`

For nine signed series, the exhibited product after removing its leading monomial has coefficients in {−1,0,1} through degree 112. This gives degree 121 in the original indexing. See [MO 151173](https://mathoverflow.net/questions/151173).

[Source or related work](../formal/signed-partitions/Seed.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="deviation"></a>

## Early deviation is necessary

**Lean source** · `deviation`

In that nine-row product, flatness through normalized degree 73 forces a deviation from a geometric sign row among rows 2–9 by exponent 56. Row one is unrestricted.

[Source or related work](../formal/signed-partitions/Deviation.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="odd-tails"></a>

## Odd periodic tails are impossible

**Lean source** · `odd-tails`

If every row eventually repeats or sign-reverses a block of odd length, coefficients are unbounded. A full flat solution must have a single row escaping every such eventual period and sign. Arbitrary tails remain open.

[Source or related work](../formal/signed-partitions/Tails.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="determinants"></a>

## Hadamard designs as determinant radices

**Reusable method** · `determinants`

The extension uses any normalized Hadamard order in the incidence construction. The proposed matching log-capacity bound is restricted to binary radix encoders with a unimodular middle block and sublinear slack. Credit [alireza-karimi’s original construction](https://github.com/lefttosolve2/open-math-agents/pull/109298).

[Source or related work](../formal/proof-development-determinants/Intervals.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="sorting"></a>

## Free reversal and rotation versus paid generators

**Conjecture** · `sorting`

Averaging both orientations gives a proposed diameter bound (n−1)(2n−1)/12 with free reversal and rotation. Accounting separately for paid reflections suggests a leading 2n²/3 lower bound in the three-generator model. The included Lean work has a narrower scope. Credit [alireza-karimi’s original example](https://github.com/lefttosolve2/open-math-agents/pull/70278).

[Source or related work](../formal/proof-development-diameters/Circular.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="goh"></a>

## Repeating a seven-element drop

**Lean source** · `goh`

A common-period translation of each intersection by its lower-endpoint slope preserves the tail count. The resulting periodic extension of the Goh witness has a CRT check, 40 small comparisons and six translates. The theorem seven extends [Mapika’s example](https://mathoverflow.net/questions/507196) to an infinite progression for the fixed ten-element set.

[Source or related work](../formal/transfers-formal/Period.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="period"></a>

## A different phase can witness each prime

**Reusable method** · `period`

Given a proved eventual period P, rule out P/p for every prime p dividing P. For each prime use any pair beyond the common start separated by a multiple of P/p and having unequal values. A single phase can conceal cancellation.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="free-end"></a>

## Eliminate a parity constraint by toggling an endpoint

**Reusable method** · `free-end`

Group admissible subsets by minimum. If including a free final endpoint never changes admissibility, every internal choice has one completion of odd size. Correct singleton and pair counts separately before applying the argument to a new family.

[Source or related work](../formal/transfers-formal)
