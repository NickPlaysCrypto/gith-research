# Probability and implicit functions

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/count-factories)

- [Which geometric counts can finite machines sample?](#geometric)
- [Disjoint tiles for a semilinear sampler](#tiles)
- [Where the stack argument stops](#stack)
- [Distinguishing losses from retries](#discount)
- [Two widths of a blackbody spectrum](#planck)
- [Counting branches in implicit exponential equations](#root-count)

<a id="geometric"></a>

## Which geometric counts can finite machines sample?

**Working paper** · `geometric` · [`NPC-MATH-000000025`](../DISCOVERIES.md#npc-math-000000025)

On independent coin streams count consecutive HT pairs before the first other pair. The paper proposes equivalence between a semilinear label partition, finite-state simulation on the closed cube and one-stack simulation on an open box. The constructive direction is formalized. The general converse still uses written arguments.

[Source or related work](../papers/count-factories/count-factories.pdf)

<a id="tiles"></a>

## Disjoint tiles for a semilinear sampler

**Lean source** · `tiles` · [`NPC-MATH-000000026`](../DISCOVERIES.md#npc-math-000000026)

Starting from a semilinear set, split overlapping covers into disjoint simple pieces. A vector has a unique tile and unique generator multiplicities. This prevents double counting when different accepting paths would represent the same outcome.

[Source or related work](../formal/count-factories/Tiles.lean) · [Exact file evidence](../earlier.json) by 2026-12-14 00:06:00 UTC

<a id="stack"></a>

## Where the stack argument stops

**Conditional result** · `stack` · [`NPC-MATH-000000027`](../DISCOVERIES.md#npc-math-000000027)

For raw coin and deterministic transitions the formal argument reaches a D-finiteness criterion. The general passage from D-finiteness to semilinearity uses external results. Allowing semialgebraic transitions is a further written extension.

[Source or related work](../formal/count-factories/DFinite.lean) · [Exact file evidence](../earlier.json) by 2026-12-14 00:48:00 UTC

<a id="discount"></a>

## Distinguishing losses from retries

**Reusable method** · `discount` · [`NPC-MATH-000000028`](../DISCOVERIES.md#npc-math-000000028)

A discounted label probability can represent survival through a random number of steps. Treat a loss as an observable outcome. Routing it back into the sampler instead changes the normalization and can hide a failed conservation identity.

[Source or related work](../formal/count-factories/Discount.lean) · [Exact file evidence](../earlier.json) by 2026-12-14 00:20:28 UTC

<a id="planck"></a>

## Two widths of a blackbody spectrum

**Conditional result** · `planck` · [`NPC-MATH-000000029`](../DISCOVERIES.md#npc-math-000000029)

Assuming complex Schanuel, the draft argues that the relative full widths at half maximum in frequency and wavelength are algebraically independent even after iterating algebraic functions, exponentials, logarithms and Lambert W. The relative widths start 1.507780209 and 1.203766122. The included algebraic lemmas do not resolve Schanuel.

[Source or related work](../notes/schanuel/README.md)

<a id="root-count"></a>

## Counting branches in implicit exponential equations

**Conditional result** · `root-count` · [`NPC-MATH-000000030`](../DISCOVERIES.md#npc-math-000000030)

For a nonzero solution of irreducible P(x,exp(x)) over algebraic numbers, a proposed Schanuel argument reads off the minimum allowed level from the larger distinct finite root count of the two end coefficients. Peak-dependent coefficients need a separate argument.

[Source or related work](../formal/schanuel-spectra/RootCount.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC
