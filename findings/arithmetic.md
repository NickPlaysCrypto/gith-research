# Number theory and algebraic geometry

[Archive](../README.md) · [Status guide](../VERIFY.md) · [Related material](../formal/fermat-hunt)

- [Eight rational points at 257](#quartic-257)
- [Changing the coefficient to 2657](#quartic-2657)
- [An explicit height bound from abc](#quartic-abc)
- [The remaining rank tests at 881 and 1297](#quartic-family)
- [A repeated gap ratio gives equal sums](#quartic-secant)
- [A finite interval in Erdős 542](#erdos-542)
- [Encode a divisor tail in base expansions](#digits)
- [The integer fourth-power fiber of 257](#quartic-fiber)
- [Rigid transport of fourth powers](#quartic-maps)
- [A strict bound on divisors of Fermat numbers](#fermat-descent)
- [Late powers give a coprimality test](#fermat-late)
- [No factor in a bounded Fermat search](#fermat-search)
- [Two divisor screens can be identical](#fermat-redundancy)
- [Recovering low bits of a norm](#fermat-norm)
- [Tangencies change the yield of an order screen](#fermat-roots)
- [Sparsity of signed binary representations](#fermat-signed)
- [The first index of a printed recurrence](#fermat-boundary)
- [A234504 at 232185](#sun-counterexample)
- [Replace modular powers with progression covers](#sun-compression)
- [Extract factors from a failed short order](#sun-cycle)
- [Factorial cost of a shared witness](#sun-pool)
- [A threshold for a factorial multiple](#sun-circuit)
- [A symbolic obstruction to product certificates](#sun-products)
- [A second suffix sieve for A217157](#suffix)

<a id="quartic-257"></a>

## Eight rational points at 257

**Working paper** · `quartic-257` · [`NPC-MATH-000000001`](../DISCOVERIES.md#npc-math-000000001)

The manuscript classifies the projective rational points on X⁴ + Y⁴ = 257 Z⁴ as the permutations and independent sign choices of [1,4,1] in the first two coordinates. It uses a two-cover descent and elliptic Chabauty. The rank step depends on Magma. Compare the [earlier public release](https://github.com/NickPlaysCrypto/fermat-quartic-257).

[Source or related work](../papers/quartic257/quartic257.pdf) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="quartic-2657"></a>

## Changing the coefficient to 2657

**Conditional result** · `quartic-2657` · [`NPC-MATH-000000002`](../DISCOVERIES.md#npc-math-000000002)

The candidate list comes from [4,7,1] by signs and interchange. The local checks at 7 and 23 replay independently. The rank upper bound, singleton descent and exhaustion by elliptic Chabauty still rely on Magma. A rank calculation alone would leave the argument incomplete.

[Source or related work](../papers/quartic2657-audit/AUDIT.md) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="quartic-abc"></a>

## An explicit height bound from abc

**Conditional result** · `quartic-abc` · [`NPC-MATH-000000003`](../DISCOVERIES.md#npc-math-000000003)

Assume the rational abc inequality at exponent 5/4 with positive integer constant K. For a primitive off-axis solution of x⁴+y⁴=cz⁴ with c positive and fourth-power-free and z positive, 1024c⁵H⁴ ≤ K¹⁶rad(c)²⁰ where H is the largest absolute coordinate. The Lean proof takes abc as a hypothesis.

[Source or related work](../formal/additional/DiagonalQuarticABC.lean)

<a id="quartic-family"></a>

## The remaining rank tests at 881 and 1297

**Conditional result** · `quartic-family` · [`NPC-MATH-000000004`](../DISCOVERIES.md#npc-math-000000004)

The reported descent gave one class for each of 337, 641, 881 and 1297. For the latter two coefficients the proposed eight-point classifications require a rank-one plus-root cover. The family scan did not establish those ranks.

[Source or related work](../notes/extra/quartic-family-scan/RESULT.md)

<a id="quartic-secant"></a>

## A repeated gap ratio gives equal sums

**Observation** · `quartic-secant` · [`NPC-MATH-000000005`](../DISCOVERIES.md#npc-math-000000005)

Two positive cross-side charts with ratio 5/27 produced 3790962⁴ + 21721639⁴ = 11748057⁴ + 21246674⁴. Arithmetic replay confirms the equality. Historical priority is unknown.

[Source or related work](../checks.py)

<a id="erdos-542"></a>

## A finite interval in Erdős 542

**Lean source** · `erdos-542` · [`NPC-MATH-000000006`](../DISCOVERIES.md#npc-math-000000006)

For 12 ≤ n ≤ 250000 the associated LCM-free-set reciprocal sum is at most one. This archive includes the R3.H1 source and the upstream R3 reduction. Larger thresholds and official acceptance are separate issues.

[Source or related work](../certificates/finite542/README.md)

<a id="digits"></a>

## Encode a divisor tail in base expansions

**Reusable method** · `digits` · [`NPC-MATH-000000007`](../DISCOVERIES.md#npc-math-000000007)

The square and translated block construction turns tail selection into second-digit counts for square-free multipliers. At multiplier one it counts all digits in bases divisible by the chosen modulus. Distribution or moment bounds remain separate premises.

[Source or related work](../formal/lean-methods/H1Methods/Arithmetic/DivisorRank.lean) · [Exact file evidence](../earlier.json) by 2026-12-13 22:57:59 UTC

<a id="quartic-fiber"></a>

## The integer fourth-power fiber of 257

**Lean source** · `quartic-fiber` · [`NPC-MATH-000000008`](../DISCOVERIES.md#npc-math-000000008)

For arbitrary vector length, recording the counts of absolute values 1 through 4 gives 37 patterns after dropping zeros. Only two have at most 12 nonzero entries. For moves exchanging a fourth power for units, the two-term solution is isolated under every size cap from 2 through 256. This is a different problem from rational points.

[Source or related work](../formal/structural-invariant)

<a id="quartic-maps"></a>

## Rigid transport of fourth powers

**Lean source** · `quartic-maps` · [`NPC-MATH-000000009`](../DISCOVERIES.md#npc-math-000000009)

An integer linear map preserving the sum of fourth powers on all inputs must place each input coordinate with a fixed sign in a distinct output coordinate. Extra output dimensions are allowed. A candidate transport can be screened on basis vectors and pairs.

[Source or related work](../formal/structural-invariant)

<a id="fermat-descent"></a>

## A strict bound on divisors of Fermat numbers

**Lean source** · `fermat-descent` · [`NPC-MATH-000000010`](../DISCOVERIES.md#npc-math-000000010)

For n ≥ 2 and 1 < q < Fₙ dividing Fₙ = 2^(2^n) + 1, the 2-adic valuation of q−1 is strictly less than 2^(n−2). Together with the lower bound n+2 this excludes proper factors at n = 2, 3, 4 and forces valuation 7 at n = 5. It leaves larger indices open.

[Source or related work](../formal/additional/Descent.lean)

<a id="fermat-late"></a>

## Late powers give a coprimality test

**Lean source** · `fermat-late` · [`NPC-MATH-000000011`](../DISCOVERIES.md#npc-math-000000011)

If Fₙ is composite, n ≥ 2 and j+1 ≥ 2^(n−2), the late_coprime lemma rules out common prime factors with a^(2^j)+1. The restriction on j matters. The result constrains search methods without certifying primality.

[Source or related work](../formal/additional/Descent.lean)

<a id="fermat-search"></a>

## No factor in a bounded Fermat search

**Negative result** · `fermat-search` · [`NPC-MATH-000000012`](../DISCOVERIES.md#npc-math-000000012)

Eleven Fermat numbers remained unresolved after the reported contiguous search covering 40 billion candidate divisors in total. A separate sparse search tested 50,331,648 positions for F₃₃. A finite miss gives no evidence of a completed Pépin test.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="fermat-redundancy"></a>

## Two divisor screens can be identical

**Reusable method** · `fermat-redundancy` · [`NPC-MATH-000000013`](../DISCOVERIES.md#npc-math-000000013)

Put q = k·2^s+1. For positive k,n,r,s with rs ≤ 2^(n−1), multiplying k^(2r)+2^(2^n−2rs) by the unit 2^(2rs) modulo q recovers Fₙ. Count the two tests as one constraint when combining filters.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="fermat-norm"></a>

## Recovering low bits of a norm

**Reusable method** · `fermat-norm` · [`NPC-MATH-000000014`](../DISCOVERIES.md#npc-math-000000014)

For the 24 embeddings indexed by units modulo 35, split into two doubling orbits. Five cyclic products followed by primitive projection give low norm bits. A separate bound is needed before a residue can identify the exact integer.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="fermat-roots"></a>

## Tangencies change the yield of an order screen

**Observation** · `fermat-roots` · [`NPC-MATH-000000015`](../DISCOVERIES.md#npc-math-000000015)

A slope-20 construction with tangencies at 5 and 7 gave 2,249 joint passes against 1,533 for the matched simple-root experiment. These are intermediate filter passes. The experiment found no divisor and does not estimate the probability of finding one.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="fermat-signed"></a>

## Sparsity of signed binary representations

**Working paper** · `fermat-signed` · [`NPC-MATH-000000016`](../DISCOVERIES.md#npc-math-000000016)

For L = 2^n with n ≥ 2 and x²+y² = 1+2^L with x,y > 1, the draft bounds L by (k(k+1)/2+1)2^(k−1) if the two coordinates together use k signed powers of two. It allows repeated powers. The ordinary unsigned argument has a separate Lean development.

[Source or related work](../notes/fermat/SIGNED.md)

<a id="fermat-boundary"></a>

## The first index of a printed recurrence

**Negative result** · `fermat-boundary` · [`NPC-MATH-000000017`](../DISCOVERIES.md#npc-math-000000017)

At n = 1 the printed strict interval 1 < q < 2^n is empty, yet F₁ = 5 is prime. This flags an endpoint in the [seed-6 discussion](https://arxiv.org/pdf/2104.04875v1#page=3). The observation does not address a revised range or another seed.

*Summary only. This edition does not include the underlying data or full argument.*

<a id="sun-counterexample"></a>

## A234504 at 232185

**Reported result** · `sun-counterexample` · [`NPC-MATH-000000018`](../DISCOVERIES.md#npc-math-000000018)

For n = 232185 the reported counterexample rules out positive k + m = n and 4φ(k) + φ(m) = 4e with 2^e−5 prime. There are 86,414 candidate exponents. Credit csjune for identifying the candidate. See [the problem and notes](https://lefttosolve.com/p/oeis-a234504) and [public evidence](https://github.com/NickPlaysCrypto/open-math-agents/tree/4a6757afd962d84cb6d8f7316df8198b200f96f0/evidence/oeis-a234504). This edition reran the small replay only. No official acceptance is asserted.

[Source or related work](../certificates/divisors/replay)

<a id="sun-compression"></a>

## Replace modular powers with progression covers

**Reusable method** · `sun-compression` · [`NPC-MATH-000000019`](../DISCOVERIES.md#npc-math-000000019)

A divisor-progression cover reduced the remaining Fermat checks from 9,768 to 7,028. Short cycles then replaced another 53 witnesses. The generator retains 6,975 long witnesses comprising 733,276,618 squarings. The savings count arithmetic operations, not elapsed time.

[Source or related work](../certificates/divisors/replay)

<a id="sun-cycle"></a>

## Extract factors from a failed short order

**Lean source** · `sun-cycle` · [`NPC-MATH-000000020`](../DISCOVERIES.md#npc-math-000000020)

For n > 1, x,r positive, x^r = 1 modulo n and x^((n−1) mod r) ≠ 1 modulo n, some k < r yields a proper factor through gcd(x^k−1,n). A short periodic orbit can supply information beyond a compositeness test.

[Source or related work](../certificates/divisors)

<a id="sun-pool"></a>

## Factorial cost of a shared witness

**Lean source** · `sun-pool` · [`NPC-MATH-000000021`](../DISCOVERIES.md#npc-math-000000021)

If a positive integer has a nontrivial gcd with each of s pairwise coprime targets, it is at least (s+1)!. Separate the pairwise-coprimality check for any concrete input list from this general obstruction. Large or structured witnesses remain possible.

[Source or related work](../certificates/divisors)

<a id="sun-circuit"></a>

## A threshold for a factorial multiple

**Reported result** · `sun-circuit` · [`NPC-MATH-000000022`](../DISCOVERIES.md#npc-math-000000022)

A depth-3,103 arithmetic certificate gives a positive multiple of 83,868! that misses 83,869!. A divisor of the base supplies 31 further exponents in the associated experiment. Depth is measured in the stated circuit model.

[Source or related work](../certificates/divisors)

<a id="sun-products"></a>

## A symbolic obstruction to product certificates

**Lean source** · `sun-products` · [`NPC-MATH-000000023`](../DISCOVERIES.md#npc-math-000000023)

The family 2^b X^a − 5 with positive a admits an Eisenstein argument at 5. A numerical product identity after specialization may still use coefficient carries. The distinction matters when attempting to turn numerical identities into general factorization proofs.

[Source or related work](../certificates/divisors/Symbolic.lean)

<a id="suffix"></a>

## A second suffix sieve for A217157

**Reported result** · `suffix` · [`NPC-MATH-000000024`](../DISCOVERIES.md#npc-math-000000024)

A fixed modulus of 2,048,000,000,000 left 76 of 119 residual classes in the local reduction. A separate decimal sweep tested five million lifts. Surviving classes leave the full problem open.

[Source or related work](https://lefttosolve.com/p/oeis-a217157)
