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
- [Propagating a quadratic character across zeros](#ward-zero-crossing)
- [Split-prime tests for four quartic covers](#quartic-split-digits)
- [A shared trace table for six quartic twists](#shared-quartic-trace-table)
- [A one-coefficient test for a dyadic character](#dyadic-character-cutoff)
- [Selecting one polynomial for many Witt-vector evaluations](#weighted-witt-selection)
- [Which sparse odd weights escape every unit test?](#unit-sawtooth-support)
- [A uniform cutoff for detecting asymmetry](#unit-sawtooth-cutoff)
- [Two signed weights give an exact energy interval](#two-weight-energy-cone)
- [An exact scalar optimum in a fermion correlation bound](#cayley-scalar-optimum)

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

<a id="ward-zero-crossing"></a>

## Propagating a quadratic character across zeros

**Lean source** · `ward-zero-crossing` · [`NPC-MATH-000000090`](../DISCOVERIES.md#npc-math-000000090)

Let c be an integer sequence with zeros exactly at multiples of r ≥ 4 and c(1) = c(2) = 1. Under the three local recurrences below, every nonzero term equals one.

**Assumptions.** Write cᵢ for c(n+i). In a nonzero triple require c₂c₀ = 1. When c₃ = 0 require c₄c₀ = c(3)c₂². When c₂ = 0 require c₄c₀ = c₃c₁.

**Evidence.** Ward.propagate uses induction and separates zeros by divisibility. Both theorems passed a fresh Lean 4.33.1 kernel and axiom check. The motivation is [Loughran’s elliptic denominator question](https://mathoverflow.net/questions/366714/) and Ward’s division polynomial recurrence.

**Limits.** The formal proof takes the character identities as hypotheses. Establishing them for a curve is a separate step. Finiteness of the exceptional primes remains open here.

**Reuse.** To extend a local square test, prove the two identities at zeros separately. This keeps the recurrence valid without dividing by a zero character.

[Ward.lean](../additions/ward-zero-crossing/Ward.lean)

<a id="quartic-split-digits"></a>

## Split-prime tests for four quartic covers

**Conditional result** · `quartic-split-digits` · [`NPC-MATH-000000091`](../DISCOVERIES.md#npc-math-000000091)

For (a,b) = (1,4), (4,7), (4,5), (1,6), set p = a⁴+b⁴. Conditional on rank one over K = ℚ(√(2p)), the points with rational projective image on the specified elliptic curve are ±P and ±P+T.

**Assumptions.** Put w = √(2p), m = a²+b², α = (2(m+ab)+w)/(a+b)², β = (−2(m−ab)+w)/(a−b)², j = α²−2, d = α−β, e = dj. Use Y² = X³+(j+2αd)X²+e(2α+d)X+e² with P = (0,e), T = (−j,0) and image α+e/X.

**Evidence.** The split primes are 23, 23, 53, 23 in that order. Replaying the four finite certificates gave joint orders 14, 14, 60, 14. The two embeddings give unequal first digits in both the reciprocal and finite charts. For p = 881 these pairs are (13,45) and (36,39) modulo 53. The calculation uses the elliptic-net approach in [Zhang, §3](https://github.com/kzoacn/math/tree/90fe9f2b74a83b6138af0063688356711ea81b78).

**Limits.** The local checks do not settle the ranks at 881 or 1297. Two higher-rank controls also had four hits in the subgroup generated by P and T.

**Reuse.** Compare both embeddings in a regular local coordinate, switch to the reciprocal at a pole and verify the rank and index hypotheses separately.

<a id="shared-quartic-trace-table"></a>

## A shared trace table for six quartic twists

**Conditional result** · `shared-quartic-trace-table` · [`NPC-MATH-000000094`](../DISCOVERIES.md#npc-math-000000094)

For p = a⁴+b⁴ an odd prime and D = p−ab√(2p), compute good local factors of y² = x³+2Dx²−D²x over ℚ(√(2p)) from the trace A of the rational curve with D = 1 and auxiliary generators in ℤ[√2].

**Assumptions.** For odd primes q distinct from p put h = (p/q), e = (2/q) in Legendre notation. In T = q^(−s), the proposed denominator for eh = −1 is 1−h(A²−2q)T²+q²T⁴. For eh = 1 it is 1−2kAT+(2q+hA²)T²−2kqAT³+q²T⁴. Take k = 0 when e = −1.

**Evidence.** For e = h = 1 choose x+y√2 of norm ±q. Modulo p put u = (a²+b²)/(ab) and read k = (−1)^(aby/2) ((x+uy)/(x−uy))^((p−1)/4) as a sign. Regenerating the table from archived base traces reproduced 57,540 factors for p in {17,257,337,641,881,1297}. Direct counts agreed on all 149 good factors through q = 101. The conductor check was motivated by [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2612.02201v1).

**Limits.** The reciprocity argument awaits independent review. The calculation omits 2 and p and provides no rank certificate.

**Reuse.** At q = 7 the denominator for p = 1297 is (1+4T+7T²)². Omitting the dyadic sign reverses its linear term. Keep that pair as a regression test.

<a id="dyadic-character-cutoff"></a>

## A one-coefficient test for a dyadic character

**Conditional result** · `dyadic-character-cutoff` · [`NPC-MATH-000000095`](../DISCOVERIES.md#npc-math-000000095)

In K = ℚ(η) with η = exp(2πi/16), the proposed conductor for the action on α = 2^(1/32) is the ideal (16). For w = Σ wⱼηʲ in the power basis, the exponent c(1+4w) is −4w₄ modulo 16.

**Assumptions.** Define c(f) by the arithmetic Artin multiplier η^c(f) on α for the odd-norm principal ideal (f). Write λ = 1−η. The proof uses the reduction to units modulo 64 before determining the smaller conductor.

**Evidence.** Using the generator strategy of [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2612.02201v1), the calculation spans 47 unit layers with nine vectors of norm 17 or 97. The last nontrivial layer for the full character has depth 31, giving λ-adic conductor exponent 32. A fresh replay reproduced the four exponents 6, 16, 24, 32 and the controls at 1,024 independent prime norms.

**Limits.** This is a written argument with arithmetic checks. The character constrains the power of two in an order and leaves its odd part undetermined. None of 11 prime norms from 102 trial lifts divided the Fermat number F₃₃.

**Reuse.** Test the proposed conductor at adjacent unit depths. For a Fermat candidate, always follow the character test with direct modular exponentiation.

<a id="weighted-witt-selection"></a>

## Selecting one polynomial for many Witt-vector evaluations

**Reusable method** · `weighted-witt-selection` · [`NPC-MATH-000000096`](../DISCOVERIES.md#npc-math-000000096)

One nonzero polynomial can satisfy a family of linear constraints and retain a uniform divisibility guarantee for every power e and every Witt multiplier u. The evaluation at the coordinates of xᵉu is divisible by x₀ raised to max(eD−E,0).

**Assumptions.** Fix a prime p, a field k and distinct candidate monomials. Weight variable i by pⁱ for degree and i pⁱ for energy. Require degree at least D and energy at most E. Assign levels s to candidates and r to constraints. For 0 < q < 1 require Σqʳ < Σqˢ and nonzero incidence only when r ≤ s. Evaluate over a commutative ring of characteristic p receiving k.

**Evidence.** Apply the [mass comparison argument in the Alpöge project reading edition](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/7837e26be27a0b389c406527c929f34747271f7f/Edition/Q/AdditionalResults/N/NonzeroSolutionByMassComparison.lean#L39-L76) to get a finite supported linear combination. Distinct monomials ensure it is nonzero. The coordinate estimate applies term by term. The saved Lean replay for mass_to_witt matches the reviewed source digest and reports only standard axioms.

**Limits.** The exponent is a guaranteed lower bound on divisibility. The constraints and level inequalities are hypotheses. This transfer gives no new proof of the abc conjecture.

**Reuse.** Choose the support using a weighted dimension comparison before applying coefficient bounds. This keeps the polynomial independent of the later input.

<a id="unit-sawtooth-support"></a>

## Which sparse odd weights escape every unit test?

**Lean source** · `unit-sawtooth-support` · [`NPC-MATH-000000097`](../DISCOVERIES.md#npc-math-000000097)

For odd N, a nonzero odd complex weight supported on at most 16 units can escape every test exactly at N = 21 or 39. Both have minimum support 12. For even N with support at most eight the complete list is 14, 42, 78 with minimum six and 20, 24, 30, 60, 120 with minimum eight.

**Assumptions.** Take N positive, G the units modulo N and B(x) the least residue divided by N minus 1/2, with B(0) = 0. Odd means W(−a) = −W(a). Require Σ W(a)B(am) = 0 over a in G for every m in G. Support counts both signs.

**Evidence.** The attached proof reduces the infinite problem to an arithmetic sieve and verifies the finite cases using explicit witnesses and lower bounds. See Separation.odd_iff and Separation.even_iff. A fresh kernel comparison passed with no admissions on Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The 180 registered statements match the fidelity and independent SafeVerify reports. An exact arithmetic replay screened 3,168 divisors.

**Limits.** The two support ceilings differ by parity. This does not classify all larger supports. Even weights disappear in every test by cancellation.

**Reuse.** For a general weight, form W(a)−W(−a) before counting support. Outside the exceptions, a sufficiently sparse difference must vanish.

[EM003g_Proof.lean](../additions/unit-sawtooth-support/EM003g_Proof.lean)

<a id="unit-sawtooth-cutoff"></a>

## A uniform cutoff for detecting asymmetry

**Reusable method** · `unit-sawtooth-cutoff` · [`NPC-MATH-000000098`](../DISCOVERIES.md#npc-math-000000098)

Suppose the first periodic Bernoulli tests vanish at all unit multipliers. If the difference W(a)−W(−a) is supported at most at n units, then N > (4n)! ((2n+1)ⁿ−1) forces W to be even.

**Assumptions.** The modulus N is positive. The complex weight is on the units modulo N. The test sums W(a)B(am), where B is the least residue divided by N minus 1/2 away from zero, with B(0) = 0.

**Evidence.** The character argument restricts a surviving odd component through a missing Euler factor. Finite Fourier inversion and a support estimate bound the order. See Uniform.uniform_all in the accompanying sparse-weight proof. The bound uses cutoff(2n).

**Limits.** This sufficient cutoff grows rapidly. The smaller arithmetic sieve is more useful for finding the exceptional small supports. There is no conclusion that W itself vanishes.

**Reuse.** Separate the parity obstruction first. Then use the order bound to replace an unbounded search with a finite one.

<a id="two-weight-energy-cone"></a>

## Two signed weights give an exact energy interval

**Lean source** · `two-weight-energy-cone` · [`NPC-MATH-000000100`](../DISCOVERIES.md#npc-math-000000100)

For real r < 0 < s, nonnegative x and y can satisfy x+y = E and x/r + y/s = H exactly when E ≥ max(rH,sH).

**Assumptions.** The two weights are nonzero and the energy contributions may vary continuously. The lemma is purely algebraic.

**Evidence.** The solution is x = −r(E−sH)/(s−r) and y = s(E−rH)/(s−r). Both directions and the example r = −2, s = 12, E = 19, H = 1 passed kernel and axiom checks on Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

**Limits.** The proof assumes that both weights are available. It establishes no spectral or dynamical premise.

**Reuse.** Use the two endpoints to construct a state at a prescribed moment. Check physical attainability and any observational constraints separately.

[SignedWeights.lean](../additions/two-weight-energy-cone/SignedWeights.lean)

<a id="cayley-scalar-optimum"></a>

## An exact scalar optimum in a fermion correlation bound

**Lean source** · `cayley-scalar-optimum` · [`NPC-MATH-000000101`](../DISCOVERIES.md#npc-math-000000101)

For 0 ≤ y ≤ 1 the maximum over real k of ((1+yk)²−k²(1−y)²)/(1+k²) is y+√((1−y)²+y²). It lies between 1+y²/2 and 1+y.

**Assumptions.** The scalar parameter y is twice a cross-block singular value in the intended Gaussian application. The attached proof assumes only its numerical range.

**Evidence.** Put R = √((1−y)²+y²). The optimum occurs at k = y/(1−y+R). Clearing denominators leaves a nonnegative square that vanishes there. Five scalar lemmas passed fresh kernel and axiom checks on Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

**Limits.** Only the scalar optimization is formalized here. The reduction from a fermionic trace norm requires additional matrix arguments.

**Reuse.** For a proposed determinant witness, optimize each scalar factor exactly and preserve the equality parameter for testing a sharpness example.

[Witness.lean](../additions/cayley-scalar-optimum/Witness.lean)
