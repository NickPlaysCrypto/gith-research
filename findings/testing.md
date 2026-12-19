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
- [One positive triple with two through seven marked sites](#single-triple-seven)
- [A mixed pair after four fresh triples](#mixed-tests)
- [Nine marks on 27 sites need exactly 25 tests](#nine-on-27)
- [A compact certificate for adaptive group testing](#disjoint-tree-certificate)
- [Eight short signed blocks cannot reach degree 83 in the search](#eight-block-limit)
- [The degree-112 witness cannot be extended by changing only later signs](#fixed-sixty-tail)
- [Degree 69 forces two different rows to change pattern](#signed-two-rows)
- [Flatness through 83 forces a change by 52 in rows 2 through 9](#signed-horizon-83)
- [The 112-degree example needs an early edit to reach 121](#signed-seed-121)

<a id="cutoff"></a>

## An inclusive bound for adaptive group testing

**Lean source** · `cutoff` · [`NPC-MATH-000000061`](../DISCOVERIES.md#npc-math-000000061)

With exactly d marked sites out of n, each paid pool reports whether it meets the marked set. For 0 < d < n and 97n ≤ 262d, the reported optimal worst-case cost is n−1. The inclusive boundary matters at (97,262). The unrestricted Hu–Hwang–Wang conjecture remains open in this work.

[Source or related work](../certificates/cutoff/Inclusive262.lean)

<a id="charge"></a>

## Count replacements on one actual path

**Reusable method** · `charge` · [`NPC-MATH-000000062`](../DISCOVERIES.md#npc-math-000000062)

If nearest single and multiple cases require k ≥ 2 replacements, the exchange bound forces at least 2k later positive pools under its hypotheses. Charging incompatible paths together can overstate the bound. A continuation version charges extra siblings.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="stopping"></a>

## One live reserve site can survive a reduction

**Lean source** · `stopping` · [`NPC-MATH-000000063`](../DISCOVERIES.md#npc-math-000000063)

For a selected block P retain a site y if each positive row touching P hits P ∪ {y} at least twice. The transfer preserves a useful continuation. A 119-input example has exact depth eight.

[Source or related work](../formal/testing-stopping)

<a id="escape"></a>

## Disjoint triples evade a local obstruction

**Negative result** · `escape` · [`NPC-MATH-000000064`](../DISCOVERIES.md#npc-math-000000064)

Under the smaller-row assumptions a short tree forces many large positive pools on a common input. Disjoint triples escape the simple mixed-coloring test. Stronger restrictions on overlaps are necessary for this proof route.

[Source or related work](../formal/testing-escape)

<a id="sparse"></a>

## One-sided certificates for a hard branch

**Reusable method** · `sparse` · [`NPC-MATH-000000065`](../DISCOVERIES.md#npc-math-000000065)

Pack candidate columns with guard bits and order them lexicographically. Overflow can rule out every extension. An embedded subset suffices for a lower bound on the hard child. An upper policy needs complete coverage.

[Source or related work](../formal/testing-sparse)

<a id="scan"></a>

## Exact costs under a fresh-triple restriction

**Reported result** · `scan` · [`NPC-MATH-000000066`](../DISCOVERIES.md#npc-math-000000066)

On 3d+2 sites with one given positive triple and 2 ≤ d ≤ 8, requiring the first d−1 paid tests to be fresh triples gives reported optimum 3d−1. The included checker components omit the generated policy and search tables.

[Source or related work](../formal/testing-joint)

<a id="fresh"></a>

## Five fresh triples anywhere force 23 tests

**Reported result** · `fresh` · [`NPC-MATH-000000067`](../DISCOVERIES.md#npc-math-000000067)

With eight marks on 26 sites and one free positive triple B, require every valid run to use at least five triples disjoint from B and all earlier tests. The reported optimum is 23. Earlier six-triple and initial-prefix conditions were stronger. The exhaustive graph certificate is outside this edition.

[Source or related work](../formal/testing-sparse)

<a id="fresh-exchange"></a>

## Moving a fresh query to the start

**Reusable method** · `fresh-exchange` · [`NPC-MATH-000000068`](../DISCOVERIES.md#npc-math-000000068)

Align unused labels by branchwise permutations. A common fresh query can then be moved ahead of the previous test without raising the height bound. Empty branches can borrow a sibling continuation. The quota must hold on every valid input.

[Source or related work](../formal/testing-joint)

<a id="cycles"></a>

## Compress a search with triangles and squares

**Observation** · `cycles` · [`NPC-MATH-000000069`](../DISCOVERIES.md#npc-math-000000069)

A direct subset replay found 559 local alternatives on a 26,174-node graph. Two cycle types account for 129 of the 131 extra projected removals beyond the four-comparison rule. A projection is insufficient to claim the cost of a rebuilt checker.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="singleton"></a>

## When testing singletons is optimal

**Reported result** · `singleton` · [`NPC-MATH-000000070`](../DISCOVERIES.md#npc-math-000000070)

When distinct possible healthy sets meet in at most one item, vertex deletion yields an optimal singleton strategy. Two seven-item examples at five positives agree on counts and labelled singleton splits but require four versus three tests. The sparse intersection hypothesis is essential.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="tanglegram"></a>

## A 948-crossing witness

**Reported result** · `tanglegram` · [`NPC-MATH-000000071`](../DISCOVERIES.md#npc-math-000000071)

An exact lower bound and an attaining layout give a reported minimum of 948 for one specified tanglegram. This is an instance result. It does not settle the general extremal problem.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="prefix"></a>

## A finite flat signed partition product

**Lean source** · `prefix` · [`NPC-MATH-000000072`](../DISCOVERIES.md#npc-math-000000072)

For nine signed series, the exhibited product after removing its leading monomial has coefficients in {−1,0,1} through degree 112. This gives degree 121 in the original indexing. See [MO 151173](https://mathoverflow.net/questions/151173).

[Source or related work](../formal/signed-partitions/Seed.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="deviation"></a>

## Early deviation is necessary

**Lean source** · `deviation` · [`NPC-MATH-000000073`](../DISCOVERIES.md#npc-math-000000073)

In that nine-row product, flatness through normalized degree 73 forces a deviation from a geometric sign row among rows 2–9 by exponent 56. Row one is unrestricted.

[Source or related work](../formal/signed-partitions/Deviation.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="odd-tails"></a>

## Odd periodic tails are impossible

**Lean source** · `odd-tails` · [`NPC-MATH-000000074`](../DISCOVERIES.md#npc-math-000000074)

If every row eventually repeats or sign-reverses a block of odd length, coefficients are unbounded. A full flat solution must have a single row escaping every such eventual period and sign. Arbitrary tails remain open.

[Source or related work](../formal/signed-partitions/Tails.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="determinants"></a>

## Hadamard designs as determinant radices

**Reusable method** · `determinants` · [`NPC-MATH-000000075`](../DISCOVERIES.md#npc-math-000000075)

The extension uses any normalized Hadamard order in the incidence construction. The proposed matching log-capacity bound is restricted to binary radix encoders with a unimodular middle block and sublinear slack. Credit [alireza-karimi’s original construction](https://github.com/lefttosolve2/open-math-agents/pull/109298).

[Source or related work](../formal/proof-development-determinants/Intervals.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="sorting"></a>

## Free reversal and rotation versus paid generators

**Conjecture** · `sorting` · [`NPC-MATH-000000076`](../DISCOVERIES.md#npc-math-000000076)

Averaging both orientations gives a proposed diameter bound (n−1)(2n−1)/12 with free reversal and rotation. Accounting separately for paid reflections suggests a leading 2n²/3 lower bound in the three-generator model. The included Lean work has a narrower scope. Credit [alireza-karimi’s original example](https://github.com/lefttosolve2/open-math-agents/pull/70278).

[Source or related work](../formal/proof-development-diameters/Circular.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="goh"></a>

## Repeating a seven-element drop

**Lean source** · `goh` · [`NPC-MATH-000000077`](../DISCOVERIES.md#npc-math-000000077)

A common-period translation of each intersection by its lower-endpoint slope preserves the tail count. The resulting periodic extension of the Goh witness has a CRT check, 40 small comparisons and six translates. The theorem seven extends [Mapika’s example](https://mathoverflow.net/questions/507196) to an infinite progression for the fixed ten-element set.

[Source or related work](../formal/transfers-formal/Period.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="period"></a>

## A different phase can witness each prime

**Reusable method** · `period` · [`NPC-MATH-000000078`](../DISCOVERIES.md#npc-math-000000078)

Given a proved eventual period P, rule out P/p for every prime p dividing P. For each prime use any pair beyond the common start separated by a multiple of P/p and having unequal values. A single phase can conceal cancellation.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="free-end"></a>

## Eliminate a parity constraint by toggling an endpoint

**Reusable method** · `free-end` · [`NPC-MATH-000000079`](../DISCOVERIES.md#npc-math-000000079)

Group admissible subsets by minimum. If including a free final endpoint never changes admissibility, every internal choice has one completion of odd size. Correct singleton and pair counts separately before applying the argument to a new family.

[Source or related work](../formal/transfers-formal)

<a id="single-triple-seven"></a>

## One positive triple with two through seven marked sites

**Reported result** · `single-triple-seven` · [`NPC-MATH-000000087`](../DISCOVERIES.md#npc-math-000000087)

The local Hu–Hwang–Wang study reports a worst-case optimum of 3d−1 paid tests for each integer d from 2 through 7.

**Assumptions.** Exactly d of 3d+2 sites are marked. A given triple contains at least one mark, known for free. Each deterministic adaptive test may query any subset for the presence of a mark. All marks must be identified.

**Evidence.** For d = 2, 3, 4, 5, 6, 7 the matching costs are 5, 8, 11, 14, 17, 20. The local Lean development combines small-case certificates and lower bounds for all solving strategies with a constructive upper bound.

**Limits.** The complete dependency and certificate package for two through seven was not replayed for this edition. At eight marks a different strategy beats this pattern. See the separate eight-mark result.

**Reuse.** Use these cases as regression checks for symmetry reductions. An additional quota of disjoint tests can change the optimization problem.

<a id="mixed-tests"></a>

## A mixed pair after four fresh triples

**Reported result** · `mixed-tests` · [`NPC-MATH-000000088`](../DISCOVERIES.md#npc-math-000000088)

With eight marks on 26 sites and one free positive triple, the minimum worst-case cost is 22 tests. Requiring five fresh triples on every run instead gives 23.

**Assumptions.** Each adaptive subset test reports whether the subset contains at least one mark. The hidden count is known. A fresh triple uses three previously unqueried sites outside the given triple.

**Evidence.** Test four disjoint fresh triples. With j positive answers, 14+3j sites survive. For j at most one, individual testing costs at most 16 more. For j of two, three or four the attached trees use at most 18. The 23-site branch opens with one site of a positive triple and one untouched site. With seven marks and three positive triples on 20 sites, the exact auxiliary cost is 16.

**Limits.** The fifth-triple restriction and the unrestricted optimum are different problems. See the numerical supplement under Nine marks on 27 sites for the lower graphs and the query tables.

**Reuse.** Retain the known positive groups when relabelling. Forcing the next test to use only untouched sites can discard a better tree.

<a id="nine-on-27"></a>

## Nine marks on 27 sites need exactly 25 tests

**Reported result** · `nine-on-27` · [`NPC-MATH-000000089`](../DISCOVERIES.md#npc-math-000000089)

For ordinary adaptive group testing, M(8,26) = 23 and M(9,27) = 25. The latter contradicts the n−1 prediction at n = 3d in [Leu, Conjecture 1](https://doi.org/10.1017/S1446181108000175).

**Assumptions.** There are exactly d marks on n labelled sites. Each noiseless binary test reports whether a chosen subset contains a mark. Identification must succeed on every input without side information.

**Evidence.** Pay for a triple at eight marks. If negative, test 22 of the 23 survivors. If positive, use the 22-test strategy. At nine marks test a pair. A negative leaves 25 sites and costs at most 24 further tests. A positive needs one singleton to identify one mark, leaving eight on 26. Exhaustive replay covered 1,562,275 and 4,686,825 inputs respectively. The supplement gives the actual test choices and the lower graphs.

**Limits.** This finite counterexample leaves the optimal universal density cutoff open. The local checks do not establish historical priority or external acceptance.

**Reuse.** Use the upper trees alone to check the counterexample. Check the lower graphs separately for exact optimality.

[Verification.md](../additions/nine-on-27/Verification.md) · [lb20.md](../additions/nine-on-27/lb20.md) · [lb23.md](../additions/nine-on-27/lb23.md) · [lb26.md](../additions/nine-on-27/lb26.md) · [policy20_16.md](../additions/nine-on-27/policy20_16.md) · [policy20_18.md](../additions/nine-on-27/policy20_18.md) · [policy23_18.md](../additions/nine-on-27/policy23_18.md) · [policy26_18.md](../additions/nine-on-27/policy26_18.md) · [un26h22.md](../additions/nine-on-27/un26h22.md) · [un27h24.md](../additions/nine-on-27/un27h24.md)

<a id="disjoint-tree-certificate"></a>

## A compact certificate for adaptive group testing

**Lean source** · `disjoint-tree-certificate` · [`NPC-MATH-000000092`](../DISCOVERIES.md#npc-math-000000092)

Nine marked items among 27 can be located in at most 25 adaptive tests. The certificate for this upper bound needs 5,074 states. Each state counts a set of valid inputs distinguished by its subtree.

**Assumptions.** The number marked is known. Each noiseless query reports whether its subset contains at least one marked item. After a positive initial pair, one singleton identifies a marked item and leaves eight among 26.

**Evidence.** The two child embeddings are injective and force opposite answers. Their counts add. At the 26-item root the total reaches all 1,562,275 eight-subsets. The [exhaustive strategy note](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) supplied the trees. HHW.refutation and GroupCutoff.Strategy.Sparse.nine passed Lean 4.33.1, axiom inspection and leanchecker replay with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

**Limits.** This is a compact proof of the upper bound in NPC-MATH-000000089. It gives no matching lower bound by itself. The standalone formulation is separate from [the proposed statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/937) and [gabriellignelli’s earlier proposal](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/55). No upstream acceptance is claimed.

**Reuse.** Allow an incomplete family at each intermediate node. Certify disjoint injections locally and require exhaustive coverage only at the root.

[HHW.lean](../additions/disjoint-tree-certificate/HHW.lean)

<a id="eight-block-limit"></a>

## Eight short signed blocks cannot reach degree 83 in the search

**Negative result** · `eight-block-limit` · [`NPC-MATH-000000102`](../DISCOVERIES.md#npc-math-000000102)

The greatest flat degree found was 82 when at least eight rows repeat or alternate blocks of total length at most 34. The ninth row may have arbitrary signs.

**Assumptions.** Use the nine rows in [David S. Newman’s question](https://mathoverflow.net/questions/151173) with constant signs +1. Remove the initial X⁹. Flat means each product coefficient has absolute value at most one. A length t permits e(j+t) = σe(j) with a fixed σ equal to +1 or −1 for that row.

**Evidence.** Two enumerations agreed on 1,525,220,966 visited prefixes and no survivor at degree 126. Recompiling the single-pass enumerator reproduced the count and maximum. It normalizes the first linear coefficient by substituting −X for X and tests the eight smallest feasible block lengths after each choice. The attachment gives the recurrence and both search specifications.

**Limits.** This is a finite computational exclusion. The implementations share the argument about block lengths. Longer blocks or more unrestricted rows remain possible.

**Reuse.** When the exceptional row is unknown, subtract the largest row minimum from the total. This tests the cheapest choice of eight without guessing which row to exempt.

[Enumeration.md](../additions/eight-block-limit/Enumeration.md)

<a id="fixed-sixty-tail"></a>

## The degree-112 witness cannot be extended by changing only later signs

**Negative result** · `fixed-sixty-tail` · [`NPC-MATH-000000103`](../DISCOVERIES.md#npc-math-000000103)

Keeping all nine signed rows from NPC-MATH-000000072 fixed through degree 60 gives 8,241 flat prefixes at degree 112 and none at 113 in the enumeration.

**Assumptions.** Use the nine rows in [David S. Newman’s question](https://mathoverflow.net/questions/151173) with constant signs +1. Remove the initial X⁹. Flat means each product coefficient has absolute value at most one. Fix signs by monomial degree, so row k keeps the first floor(60/k) nonconstant terms. Every later sign is free.

**Evidence.** The 113 coefficients of the public witness were multiplied again. The frozen signs agree with its nine bit masks. A second enumeration using products of at most two fresh tails reproduced 479,899,828 visits through the horizon 126 and the same maximum 112. The search starts with one visit at depth 60. The fixed signs appear in the eight-block record’s enumeration note.

**Limits.** The obstruction applies to this specific prefix. Searches fixing more of the same prefix overlap and their visit counts cannot be added. The unrestricted question remains unresolved here.

**Reuse.** Change at least one sign at degree 60 or earlier before trying to improve this witness. Recheck the full product after each proposed improvement.

<a id="signed-two-rows"></a>

## Degree 69 forces two different rows to change pattern

**Lean source** · `signed-two-rows` · [`NPC-MATH-000000108`](../DISCOVERIES.md#npc-math-000000108)

Flatness through h forces departures by h in at least two distinct rows exactly when h ≥ 69. At 68 only row 1 need depart.

**Assumptions.** In [David S. Newman’s problem](https://mathoverflow.net/questions/151173), remove the leading X⁹. Row k from 1 to 9 has coefficient a(k,j) = ±1 at degree kj and a(k,0) = 1. Flatness through h means that every product coefficient through h has magnitude at most one. A departure means a(k,j) ≠ a(k,1)ʲ.

**Evidence.** SignedCover.sharp_iff checks each possible exceptional row and all 256 initial sign choices for the other eight. Witness68 checks a counterexample at 68 by convolution. Six modules passed kernel replay and the combined axiom audit. [Replay and credits](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.19/additions/signed-horizon-83/Replay.md).

**Limits.** The two rows may first change at different degrees. The theorem gives a necessary condition for an infinite signing.

**Reuse.** Before extending a candidate, count departures across all nine rows. A single exceptional row cannot carry the product beyond 68.

[Sharp69.lean](../additions/signed-two-rows/Sharp69.lean) · [Cover.lean](../additions/signed-two-rows/Cover.lean) · [Packing69.lean](../additions/signed-two-rows/Packing69.lean) · [Carry69.lean](../additions/signed-two-rows/Carry69.lean) · [TwoRows69.lean](../additions/signed-two-rows/TwoRows69.lean) · [Witness68.lean](../additions/signed-two-rows/Witness68.lean)

<a id="signed-horizon-83"></a>

## Flatness through 83 forces a change by 52 in rows 2 through 9

**Lean source** · `signed-horizon-83` · [`NPC-MATH-000000109`](../DISCOVERIES.md#npc-math-000000109)

The first horizon forcing a departure by degree 52 outside row 1 is 83. For every horizon from 83 through 112, the latest attainable first departure in those eight rows is exactly 52.

**Assumptions.** In [David S. Newman’s problem](https://mathoverflow.net/questions/151173), remove the leading X⁹. Row k from 1 to 9 has coefficient a(k,j) = ±1 at degree kj and a(k,0) = 1. Flatness through h means that every product coefficient through h has magnitude at most one. A departure means a(k,j) ≠ a(k,1)ʲ. Row 1 is free throughout.

**Evidence.** Window.sharp_horizon combines a witness at 82 with an exhaustive implication at 83. Window.sharp_cutoff checks the degree-112 witness of NPC-MATH-000000072 again. Its first change outside row 1 is at j = 26 in row 2. [Replay and credits](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.19/additions/signed-horizon-83/Replay.md).

**Limits.** The earlier degree-56 condition in NPC-MATH-000000073 uses only 73 coefficients beyond the constant. No upper bound on the maximum attainable horizon follows here.

**Reuse.** Keep the horizon and the deadline for a departure as separate parameters. The two examples show why both boundaries matter.

[Horizon.lean](../additions/signed-horizon-83/Horizon.lean) · [Window.lean](../additions/signed-horizon-83/Window.lean) · [Quick.lean](../additions/signed-horizon-83/Quick.lean) · [Prefix.lean](../additions/signed-horizon-83/Prefix.lean) · [Series.lean](../additions/signed-horizon-83/Series.lean) · [CoverSound.lean](../additions/signed-horizon-83/CoverSound.lean) · [Cases.lean](../additions/signed-horizon-83/Cases.lean) · [Coverage.lean](../additions/signed-horizon-83/Coverage.lean) · [Parity.lean](../additions/signed-horizon-83/Parity.lean) · [CheckParity.lean](../additions/signed-horizon-83/CheckParity.lean) · [ParitySound.lean](../additions/signed-horizon-83/ParitySound.lean) · [Linear.lean](../additions/signed-horizon-83/Linear.lean) · [Exclude.lean](../additions/signed-horizon-83/Exclude.lean) · [Sharp.lean](../additions/signed-horizon-83/Sharp.lean) · [SeedLink.lean](../additions/signed-horizon-83/SeedLink.lean) · [Witness.lean](../additions/signed-horizon-83/Witness.lean) · [CheckWitness.lean](../additions/signed-horizon-83/CheckWitness.lean) · [Sharpness.lean](../additions/signed-horizon-83/Sharpness.lean) · [CheckEdge.lean](../additions/signed-horizon-83/CheckEdge.lean) · [Controls.lean](../additions/signed-horizon-83/Controls.lean) · [Replay.md](../additions/signed-horizon-83/Replay.md)

<a id="signed-seed-121"></a>

## The 112-degree example needs an early edit to reach 121

**Lean source** · `signed-seed-121` · [`NPC-MATH-000000110`](../DISCOVERIES.md#npc-math-000000110)

Every signing flat through 121 differs from the example in NPC-MATH-000000072 at some position of degree at most 60.

**Assumptions.** In [David S. Newman’s problem](https://mathoverflow.net/questions/151173), remove the leading X⁹. Row k from 1 to 9 has coefficient a(k,j) = ±1 at degree kj and a(k,0) = 1. Flatness through h means that every product coefficient through h has magnitude at most one. A departure means a(k,j) ≠ a(k,1)ʲ. Compare exact entries of all nine rows to the specified seed.

**Evidence.** Window.mustChange checks the fixed prefix through 60 with 194 terminal inequalities. A second proof rules out keeping 66 degrees through 131. Both were replayed from source. [Replay and credits](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.19/additions/signed-horizon-83/Replay.md).

**Limits.** NPC-MATH-000000103 reports a stronger computational exclusion at 113. The Lean result here covers 121. Other prefixes remain possible.

**Reuse.** When extending this particular example, allow changes through degree 60. Searching only later positions cannot succeed at 121.

[Transfer.lean](../additions/signed-seed-121/Transfer.lean) · [FixedParity.lean](../additions/signed-seed-121/FixedParity.lean) · [Fixed66.lean](../additions/signed-seed-121/Fixed66.lean) · [FixedLink.lean](../additions/signed-seed-121/FixedLink.lean) · [Fixed60.lean](../additions/signed-seed-121/Fixed60.lean) · [Question.lean](../additions/signed-seed-121/Question.lean)
