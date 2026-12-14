# Structural invariants and certified proof transport

This Lean package formalizes the four milestones in *Structural geometry of mathematical discovery*, version 0.1 (10 December 2026). The strongest restriction is arithmetic. Every integer linear map preserving the sum of fourth powers on every input places each input coordinate in a distinct output coordinate, with a fixed sign. The theorem allows extra output coordinates and zero-dimensional spaces.

## The fourth-power fiber at 257

For any finite integer vector whose fourth powers sum to 257, every nonzero absolute coordinate is 1, 2, 3, or 4. Writing their multiplicities as `(a,b,c,d)` gives `a + 16b + 81c + 256d = 257`. Lean proves that all 37 enumerated vectors of counts occur, that the list has no duplicates, and that the enumeration is exhaustive. Counting discards signs, order, and zero padding.

| Nonzero entries | Counts | Fourth-power representation |
| --- | --- | --- |
| 2 | (1, 0, 0, 1) | 1 + 256 |
| 12 | (0, 11, 1, 0) | 11 × 16 + 81 |

These are the only two representations with at most 12 nonzero entries up to the stated identifications. Under the specified moves, an item of weight 16, 81, or 256 can be exchanged for that many units. Every first move out of the two-term representation reaches 257 ones. This makes that representation isolated under any dimension cap from 2 through 256. Even a cap of 12 admits both endpoints and disconnects them.

The shortest unrestricted path between the two rows has **13 moves**. Expanding the 4 and collecting eleven 2s and one 3 attains the bound. The integer quantity `b+c−d` changes by at most one at each move and increases from −1 to 12. Both the upper and lower bounds are kernel-checked.

## What reversing the moves proves

For any finite family of natural weights, two configurations are connected by unit exchanges exactly when they have equal mass. On each such fiber their shortest distance is the sum, over the nonunit types, of the absolute differences between their counts. Keep the items present at both ends. Expand only the starting surplus. Doing the same at the target leaves an identical intermediate state, since the masses agree. Reverse the target expansion to finish. Each legal move changes only one nonunit count by one, so the route attains the lower bound. This concerns the unrestricted graph. A cap on the number of items can remove intermediate states.

The coordinate rigidity theorem also supplies an explicit linear left inverse. Read each selected output coordinate and apply its sign again. Consequently a linear map preserving every fourth-power sum from n integer coordinates into m coordinates requires n ≤ m. [Inverse theorems](../../formal/structural-invariant/Invariant/Inverse.lean)

## Theorem map

| Directive | Lean modules | Checked statements |
| --- | --- | --- |
| A1–A3 | [Core](../../formal/structural-invariant/Invariant/Core.lean), [Examples](../../formal/structural-invariant/Invariant/Examples.lean) | Equisatisfiability, inverse laws on solution subtypes, composition, identity, associativity, and restriction to invariant fibers. Constant maps on Booleans give a noninjective certificate. |
| B1–B4, C1 | [PowerSum](../../formal/structural-invariant/Invariant/PowerSum.lean) | Coordinatewise lifting with existential recovery, tensor powers including the empty product, signed permutations, quartic parity modulo 16, and signed-coordinate rigidity for any two dimensions. |
| C2 | [Fiber](../../formal/structural-invariant/Invariant/Fiber.lean), [QuarticFiber](../../formal/structural-invariant/Invariant/QuarticFiber.lean) | Complete duplicate-free enumeration, the 12-entry threshold, a magnitude bound for arbitrary integer vectors, and a list realizing each count tuple. |
| C3 | [Fiber](../../formal/structural-invariant/Invariant/Fiber.lean), [FiberDistance](../../formal/structural-invariant/Invariant/FiberDistance.lean) | Mass conservation, exact normalization length, a path between any two states of equal mass, a dimension bound for positive weights, and the exact distance and forced first move at 257. |
| D1–D3 | [Transport](../../formal/structural-invariant/Invariant/Transport.lean), [Examples](../../formal/structural-invariant/Invariant/Examples.lean) | Reachability transport, composition of typed commuting squares, observable-preserving chains of equivalences, and a Boolean loop that moves a witness. |
| E1–E3 | [Geometry](../../formal/structural-invariant/Invariant/Geometry.lean), [Metric](../../formal/structural-invariant/Invariant/Metric.lean), [Examples](../../formal/structural-invariant/Invariant/Examples.lean) | Minimum directed walk cost with infinity for unreachable pairs, triangle inequality, a metric under positive symmetric costs and connectivity, backward proof translators, and weighted observable pseudometrics. The star on five vertices and a square with an isolated vertex have equal rational adjacency characteristic polynomials and admit no graph isomorphism. |
| F1–F3 | [Search](../../formal/structural-invariant/Invariant/Search.lean), [Discovery](../../formal/structural-invariant/Invariant/Discovery.lean) | Exact and noisy net minima, executable first-success search, charged failed attempts, bounded work and ranked selection. |
| G1–G3 | [Complexity](../../formal/structural-invariant/Invariant/Complexity.lean) | Repeated squaring uses exactly n multiplications in a shared program and 2ⁿ−1 in its expanded tree, with equal evaluations in any monoid. Termination and confluence give unique normal forms. Sorting absolute values gives a concrete normal form. Common-core certificates deliver every indexed proposition. |
| H1–H3 | [Extensions](../../formal/structural-invariant/Invariant/Extensions.lean) | Rank-decreasing iteration reaches a fixed point within the initial natural rank and transports truth back. Koopman pullback is linear, preserves invariant observables, and acts on coefficients under a supplied closure identity. A predicate-preserving map into a subset gives universal and existential localization. |
| I1–I3 | Experiment, axiom audit, verification record | One finite comparison, a certified fingerprint counterexample, a pinned build, kernel replay, and per-declaration axiom output. |

## What the discovery theorem requires

[The combined theorem](../../formal/structural-invariant/Invariant/Discovery.lean) studies a finite domain and an ordered list of candidates. The hypotheses have operational meaning.

- Successful candidates cover the domain within distance ε. The search may encounter failures before its first success.
- A translator converts derivations backward along every admissible edge with a proved additive size overhead. For each relevant pair, routes in both directions have cost at most K times their distance.
- The estimate has uniformly bounded error δ on successful candidates, and the list is ordered by estimate.
- Setup, each attempted candidate, and final checking have explicit cost caps G, B, and T. A strict comparison requires an independently justified lower bound H on the baseline in the same units.
- A checked derivation of a selected judgment implies the common proposition Q, and Q implies each target.

Under these hypotheses the **actual first successful candidate** has minimum derivation size at most the domain optimum plus Kε + 2δ. It returns a derivation, yields every target through the common core, and its charged work beats the specified baseline when G + MB + T < H for M listed candidates. The approximation bound measures the shortest derivation available at the selected candidate. The returned derivation may be longer. The hypotheses leave calibration, coverage, costs, and baseline lower bounds to be established on each application.

The finite H results give exact statements about maps and predicates. Applications to physical universality, spectral identification of dynamics, and gauge models require a specified system and validated hypotheses.

## Finite search comparison

Both algorithms were asked to enumerate the full count fiber at 257. Breadth-first search also recorded shortest distances. A third implementation pruned the exhaustive baseline using the remaining weight at each stage.

| Method | Observed work | Output |
| --- | --- | --- |
| Breadth-first from (1,0,0,1) | 37 states removed from the queue, 222 move directions tested, 104 legal directed transitions | All 37 states and their distances from the start |
| Exhaustive bounded triples | 136 triples tested | The same 37 states |
| Exhaustive residual enumeration | 37 complete triples emitted, plus internal loop iterations | The same 37 states |

The methods agree exactly. The residual baseline already emits each valid tuple once. These operation counts establish no runtime advantage for graph search.

The first I1 held-out study compared five deterministic proof-selection methods on 24 Mathlib theorems across four families. All five solved 0/24 within two attempts. All eight candidate scripts failed across the sample, while replaying the published proofs succeeded on 24/24. Successful-candidate coverage is therefore the missing hypothesis for this portfolio. Study and controls

## Reproduce

From this directory, with the pinned Lean toolchain and Mathlib dependencies available, run the following. The audit script uses the enclosing H1 checkout and its Python environment.


The verification record includes a second build from a fresh project directory, dependency commit checks and source hashes. It reused cached dependency objects on the same host. The Python search is outside Lean's trusted proof chain.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
