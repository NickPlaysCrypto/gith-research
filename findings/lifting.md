# Discrete geometry, topology and repair

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/lean-methods/H1Methods/Switch)

- [Simultaneous lifting of event records](#signatures)
- [Growth of a repetition number](#magnus)
- [Full lines and universal faces](#latin)
- [A census at order five](#census)
- [Packing deficits in connected supports](#packing)
- [Binary margins with three layers](#slim)
- [The same polytope with different torsion](#torsion)
- [A minimal switch with global consequences](#switch)
- [Identical local profiles can hide different topology](#rips)
- [Why fewer than four pairs do not suffice](#minimality)
- [Odd cycles and an integral cokernel](#odd-minor)
- [Identical finite models and undecidable soficity](#one-relation)
- [Small triangle error need not imply small repair](#repair-failure)
- [A bounded walk test for finite labels](#walk-repair)
- [Recovering a triangle test on an enlarged graph](#disk-repair)
- [Why contractible path substitutions can fail](#section)

<a id="signatures"></a>

## Simultaneous lifting of event records

**Working paper** · `signatures` · [`NPC-MATH-000000045`](../DISCOVERIES.md#npc-math-000000045)

The five-type construction separates finite-depth feasibility from a single repetition valid at every depth. At modulus two the proposed first failed integral depth for L copies is three plus the largest power of two dividing L. The binomial formula was tested in 352 cases.

[Source or related work](../papers/signature-lifting/2026-12-11-signature-lifting.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="magnus"></a>

## Growth of a repetition number

**Conjecture** · `magnus` · [`NPC-MATH-000000046`](../DISCOVERIES.md#npc-math-000000046)

For partial projections of free groups the proposed law is Lₙ = Θ(n^k), with k counting obstruction primes. Horizontal Magnus coefficients give the lifting test in the paper. Do not infer the growth law for unrestricted projection systems.

[Source or related work](../papers/signature-lifting/power-lifting.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="latin"></a>

## Full lines and universal faces

**Working paper** · `latin` · [`NPC-MATH-000000047`](../DISCOVERIES.md#npc-math-000000047)

The proposed maximum M(n) = n for n ≥ 4 concerns the full-line problem of Linial, Luria and Trakhtman. The universality construction allows at most three entries per line. The note treats support size, rank and denominators separately.

[Source or related work](../papers/signature-lifting/tristochastic.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="census"></a>

## A census at order five

**Observation** · `census` · [`NPC-MATH-000000048`](../DISCOVERIES.md#npc-math-000000048)

For simple index-two and complementary index-three supports the reported count is 2,728 main classes and 25,509,317,760 labelled objects. Convolution and stabilizer checks supplement the finite Lean cases. Higher-order exclusions require separate computation.

[Source or related work](../papers/signature-lifting/extensions.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="packing"></a>

## Packing deficits in connected supports

**Working paper** · `packing` · [`NPC-MATH-000000049`](../DISCOVERIES.md#npc-math-000000049)

The construction gives exact deficits 2/49 and 1/25 with connected support. For the base-five family the reported reconfiguration depth lies between q and q+27. The estimates depend on the permitted moves.

[Source or related work](../papers/signature-lifting/packing.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="slim"></a>

## Binary margins with three layers

**Working paper** · `slim` · [`NPC-MATH-000000050`](../DISCOVERIES.md#npc-math-000000050)

A proposed answer to Yu’s §7 uses fractional coloring clauses, mirror cycles and paths. The strengthened construction places each positive pair in two or three triangles and preserves a strictly positive witness. Compare the [earlier construction](../papers/signature-lifting/slim.pdf).

[Source or related work](../papers/signature-lifting/binary.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="torsion"></a>

## The same polytope with different torsion

**Conjecture** · `torsion` · [`NPC-MATH-000000051`](../DISCOVERIES.md#npc-math-000000051)

The draft proposes simultaneous realization of a positive-dimensional rational affine polytope and a finite abelian group with a marked class. A rational face description can discard the integral obstruction needed for lifting.

[Source or related work](../papers/signature-lifting/joint.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="switch"></a>

## A minimal switch with global consequences

**Working paper** · `switch` · [`NPC-MATH-000000052`](../DISCOVERIES.md#npc-math-000000052)

Two binary margin instances differ by one rectangle switch. The proposed reduction encodes presentation triviality in homotopy equivalence and fundamental group isomorphism. The unchanged integral polytope alone cannot certify the topological claim.

[Source or related work](../papers/signature-lifting/switch.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="rips"></a>

## Identical local profiles can hide different topology

**Working paper** · `rips` · [`NPC-MATH-000000053`](../DISCOVERIES.md#npc-math-000000053)

Moving two labelled points changes four distances while preserving ranked distances at every point. The draft studies identical barcodes with different Rips homotopy behavior, motion planning and integral fibers. The complete geometric reduction remains a written argument.

[Source or related work](../papers/signature-lifting/switch-applications.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="minimality"></a>

## Why fewer than four pairs do not suffice

**Reusable method** · `minimality` · [`NPC-MATH-000000054`](../DISCOVERIES.md#npc-math-000000054)

Draw an edge for each changed distance. A leaf contradicts the fixed distance multiset at its vertex. A triangle cannot change all three values while preserving all three labelled multisets. This gives a quick obstruction before attempting a construction.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="odd-minor"></a>

## Odd cycles and an integral cokernel

**Lean source** · `odd-minor` · [`NPC-MATH-000000055`](../DISCOVERIES.md#npc-math-000000055)

The 13m-square incidence minor has determinant 2^m and cokernel (ℤ/2ℤ)^m under the represented wiring assumptions. Triangular cofactors and alternating recurrence separate this statement from the cokernel of the whole matrix.

[Source or related work](../formal/lean-methods/H1Methods/Switch/OddMinor.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="one-relation"></a>

## Identical finite models and undecidable soficity

**Conditional result** · `one-relation` · [`NPC-MATH-000000056`](../DISCOVERIES.md#npc-math-000000056)

The one-relation construction assumes a torsion-free non-sofic group and a torsion-free finitely presented group with undecidable word problem. It encodes the word problem while preserving finite solution tuples. The Lean implications leave existence of the required inputs separate.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="repair-failure"></a>

## Small triangle error need not imply small repair

**Negative result** · `repair-failure` · [`NPC-MATH-000000057`](../DISCOVERIES.md#npc-math-000000057)

For the two original wirings, the reported defect is 1/k while optimal worst-edge repair stays at 1/4 for k ≥ 2. Arbitrary amplification of the original local test cannot establish uniform repair.

[Source or related work](../formal/signature-lifting-switch-adversarial)

<a id="walk-repair"></a>

## A bounded walk test for finite labels

**Working paper** · `walk-repair` · [`NPC-MATH-000000058`](../DISCOVERIES.md#npc-math-000000058)

The path substitution uses walks of length at most 13. Closed walks of length at most 14 give a residual between optimal maximum repair and 14 times that value in the stated finite-label model. Extra faces can change the fundamental group.

[Source or related work](../papers/signature-lifting/switch-contractible.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="disk-repair"></a>

## Recovering a triangle test on an enlarged graph

**Working paper** · `disk-repair` · [`NPC-MATH-000000059`](../DISCOVERIES.md#npc-math-000000059)

With the prescribed slot schedule, common disk fillings and cancelling prefixes give decoder constants 13 on the enlarged graph and 12 on disk edges. The sharpness construction tests the larger model. It does not repair the original counterexample without changing the graph.

[Source or related work](../papers/signature-lifting/switch-review.pdf) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC

<a id="section"></a>

## Why contractible path substitutions can fail

**Negative result** · `section` · [`NPC-MATH-000000060`](../DISCOVERIES.md#npc-math-000000060)

A fixed path substitution which flattened every finite assignment via contractible comparisons would force a section to a free group. The surviving marker invisible to all finite images obstructs such a section under the construction’s hypotheses.

[Source or related work](../formal/signature-lifting-switch-review/Contractible.lean) · [Exact file evidence](../earlier.json) by 2026-12-14 01:00:09 UTC
