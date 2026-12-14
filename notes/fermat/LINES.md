# What transferred from the Left to Solve prime collection?

**11 December 2026.** We found a practical way to test more primes with the right power of two in their order per CPU second. **No new divisor of $F_{33}$ was found.** The ordinary contiguous search and the previous Pépin checkpoint keep their separate meanings. The new runs are samples.

The supplied folder contained a survey, an HTML view, 345 method records with proof links, and a 3,093-row screening index. All 345 IDs occur in the HTML and in the index. The other 2,748 index entries have no method summaries there. We screened the selected records and inspected relevant sections of 16 linked Lean files at their recorded revisions. We did not recompile the external proofs or assume their problem statements imply our results. The local method CSV has SHA-256 **c902b65009dc52a0ffd55e4cfef7a4f9fcc1b7f6fc816c49a14e514a3cd14d74**.

## The useful chain

1. **Start with the order.** [A269454](https://github.com/lefttosolve2/open-math-agents/blob/e2ec4436c582c6bdcdc669f1a4ac6c3fd02ea863/proofs/oeis-a269454.lean#L5-L18) separates orders at prime factors. [A089587](https://github.com/lefttosolve2/open-math-agents/blob/b6f28ba3531178a2787174e2fc70e1c7c0b0691e/proofs/oeis-a089587.lean#L3-L8) arranges different local orders for the two factors of $F_5$. For us the useful operation is projecting away the odd part of a candidate group. Specifying two different residues by CRT from the outset would require the unknown factors.
2. **Go back to coordinates.** [A368207](https://github.com/lefttosolve2/open-math-agents/blob/7c5d9c509cb97f63a7d9657b4d0151e38b9694eb/proofs/oeis-a368207.lean#L4-L16) distinguishes lattice bases and accounts for overlaps. [A247339](https://github.com/lefttosolve2/open-math-agents/blob/930ba550aadc884f5423b834f77fe3df270c3c98/proofs/oeis-a247339.lean#L32-L49) works with a square root of $-1$ at a factor. We used an odd-coordinate inverse to recover a slope and an intercept from a Gaussian representation. This gives a check on what the forward generator misses.
3. **Sieve the resulting lines.** [A060212](https://github.com/lefttosolve2/open-math-agents/blob/ad75994f2a14acdef6a6d045e14dfa934a49f6f5/proofs/oeis-a060212.lean#L472-L503) counts forbidden residue classes for a simultaneous sieve. In our application a quadratic norm splits into two linear forms at some primes and has only a common zero at others. This lets us strike arithmetic progressions of positions. The implementation uses an elementary sieve. It does not invoke the Selberg bound.
4. **Test the same prime again.** [A397683](https://github.com/lefttosolve2/open-math-agents/blob/d9eec28ad051f9f62a36c48c4808a43ebd99365e/proofs/oeis-a397683.lean#L3-L16) separates selected factors of a multiplicative group. We used exact modular powers to remove the 3, 5, 7, 11 and 13 parts of an order as diagnostics. [A294074](https://github.com/lefttosolve2/open-math-agents/blob/e61eca110d9e393209801fda6620757db15af78b/proofs/oeis-a294074.lean#L7-L14) gives a composite passing a proposed test. We check the prime condition with an additional factorization argument and keep the final Fermat congruence independent.
5. **Return a hit to the circle.** Convert the point of norm $q$ to a rational rotation of the known point of norm $F_n$. Extract a divisor again with our [previous gcd lemma](INVERSE.md). This worked for all seven control factors.

The main change is at step 3. Our [old two-square generator](ORDER-MAP.md) solved a new lifting problem at each position and used trial division. It managed only 0.43 and 0.93 times the ordinary rate of eligible primes at $e=35,36$. A line retains the congruence for millions of positions, making a shared sieve possible.

## Held-out results for $F_{33}$

Write $q=1+2^e k$ with $k$ odd. Call a prime eligible when $v_2(\operatorname{ord}_q 2)=34$. Only primes in this class can divide $F_{33}$. They still need **odd part one**. Each cell below pools three different rows of $2^{22}$ positions each. The two arms used different coefficients in the same size range. CPU rates include setup, sieving and two modular implementations for every survivor. We ran the order diagnostics in a separate pass.

| $e$ | Ordinary eligible | Centered eligible | Ordinary eligible/s | Centered eligible/s | Rate ratio | Ratio after weighting by $1/k$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 35 | 191,398 | 559,945 | 263,860 | 509,730 | 1.93 | 1.93 |
| 36 | 94,522 | 758,944 | 129,240 | 518,390 | 4.01 | 4.00 |
| 37 | 46,586 | 257,781 | 63,790 | 250,000 | 3.92 | 3.91 |
| 38 | 23,756 | 131,214 | 32,430 | 126,380 | 3.90 | 3.88 |
| 39 | 11,711 | 74,977 | 16,050 | 63,920 | 3.98 | 3.94 |

**Two different priorities.** For the highest measured count of eligible primes, use $e=36$. For the highest size-weighted score among the tested rows, use $e=38$. If the odd component acted like a uniform element of a cyclic group of size $k$, the chance of identity within that component would be $1/k$. The centered $e=38$ rows scored $7.39\times10^{-13}$ per CPU second, **2.80 times** the best ordinary arm ($e=35$, $2.64\times10^{-13}$). This is an allocation heuristic. The absolute score is tiny. There is no measured improvement in factor discovery and no primality inference.

**How the method changed.** We first ran 45 rows at the five exponents, comparing consecutive odd coefficients, lines with a positive starting coordinate, and lines with intercepts selected by small prime conditions. In that pilot, weighting by $1/k$ gave these rates relative to ordinary scanning at the same exponent.

| $e$ | First lines | Selected intercepts | Centered, new sample |
| ---: | ---: | ---: | ---: |
| 35 | 1.91 | 1.94 | 1.93 |
| 36 | 3.69 | 3.74 | 4.00 |
| 37 | 3.50 | 3.61 | 3.91 |
| 38 | 2.94 | 2.96 | 3.88 |
| 39 | 2.99 | 3.02 | 3.94 |

Forcing a split prime into the intercept and avoiding six small inert primes gave more surviving candidates but usually paid for them in modular checks. The larger penalty came from growth along the line. In one $e=38$ row the final $k$ was 76% larger than the initial $k$. We moved the middle near the minimum of the quadratic and halved the coordinate step for even $e$. In the three new $e=38$ rows the maximum within-row change relative to the minimum was under 0.67%. Their individual weighted ratios against the paired ordinary rows were 3.85, 3.95 and 3.82. These are short single-machine measurements, with three timing passes per row. Centering, step size and intercept selection changed together. The comparison does not isolate their individual effects.

## From a lattice point to a search line and back

Let $A=1+c^2$, $x=J+cz$, $W=cx+z$. Then

$$
q=x^2+z^2,\qquad A q=J^2+W^2,\qquad W=cJ+A z .
$$

Use $c=4,8,16,16,16$ for $e=35,\dots,39$, respectively. In the first pass take $H=2^{\lfloor e/2\rfloor+1}$ and $T=0$. In the centered pass take $H=2^{\lceil e/2\rceil}$ and set $T=0$ for odd $e$ and $H/2$ for even $e$.

1. Lift an odd root $J\equiv1\bmod 4$ of $J^2\equiv A(1+2^e)-T^2\bmod 2^{e+1}$. Such roots exist since the right side is 1 modulo 8. Adding $2^{j-1}$ toggles bit $j$ of an odd square for $j\ge3$. Shift $J$ by multiples of $2^e$ to choose the height. Require $\gcd(J,A)=1$.
2. Solve $z_0\equiv(T-cJ)/A\bmod H$. The denominator is odd. Step along $z=z_0+Ht$. Then $W=T+Hu$ for integer $u$. At an even centered exponent, $W^2-T^2=H^2u(u+1)$ is divisible by $2^{e+1}$. In the other cases $2^{e+1}\mid H^2$. Dividing by odd $A$ gives $q\equiv1+2^e\bmod 2^{e+1}$ throughout.
3. Because $z\equiv-cJ/A\bmod H/2$ in our rows, $v_2(z)=v_2(c)$. For primes $q\equiv1\bmod16$, the [quartic and octic criteria following Berndt and Evans, Theorem 3.17](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=18) make the order valuation exactly $e-1$ for $v_2(z)=2$, exactly $e-2$ for valuation 3, and at most $e-3$ for valuation 4 or higher. Only the first two rows force 34. All five are checked arithmetically.
4. For an odd sieve prime $p\equiv1\bmod4$, find $i^2=-1\bmod p$ and solve $J+(c\pm i)(z_0+Ht)=0\bmod p$. A zero slope with nonzero constant has no roots. If $p\mid J$ the roots coalesce at $z=0$. For $p\equiv3\bmod4$, the only possibility is $p\mid J$ and $p\mid z$. Every strike has $p\le10^6<q$.
5. Reverse the construction using $c=(T-z)x^{-1}\bmod H$ for any odd $x$. Then $J=x-cz$ satisfies the required squared congruence. For a complete enumeration one must include all relevant slopes, both root signs modulo $2^e$, and all needed translates. The large experiment samples only a few. The small experiment used the uncentered formula with both signs.

**No double counting of qualifying primes within this experiment.** The ordinary intervals are disjoint and below the minima of the lines for each $e$. Different $e$ are distinct by the exact valuation of $q-1$. A prime has a unique sum-of-two-squares representation up to signs and order. The odd leg fixes the order. The early and centered rows use disjoint ranges of $|z|$ at each $e$, checked on their endpoints. Within either family $z$ has fixed sign. Opposite signs for $x$ at fixed $z$ would imply $J_1+J_2=-2cz$, impossible modulo 4 since both intercepts are 1 modulo 4. The same sign fixes $J$ and the position. Composite values can repeat. No global uniqueness relative to unrelated searches is claimed.

## Proving the eligibility count

Put $B=2^{34}$ and $R=2^{2^{33}}\bmod q$. The exact factor test is $R=-1\bmod q$. For a prime, $R^k=-1$ is equivalent to eligibility. Raising 2 to odd $k$ removes its odd order component, which divides $k$. The remaining order must be exactly $B$ for the next $2^{33}$ power to give $-1$.

**Primality is checked separately.** If $R^k=-1\bmod q$, the same sign holds at every prime $p\mid q$. The order at $p$ divides $2k2^{33}$ but does not divide $k2^{33}$. Thus $B\mid p-1$. All divisors of $q$ are 1 modulo $B$. Our $q$ lie below $B^3$. If composite, write $q=(1+Ba)(1+Bb)$ for positive $a,b$. Since $a+b\le ab+1$, the bound on $q$ forces $a+b<B$. Otherwise $ab\ge B-1$ and $q\ge1+B^3$.

Therefore the two base-$B$ digits of $(q-1)/B$ must be $a+b$ and $ab$, in that order starting from the low digit. Check whether the discriminant is a square with positive product. A valid split gives the two factors, and absence of a split proves primality under the sign condition. This is a special case of the idea behind the [Brillhart–Lehmer–Selfridge cube-root criterion](https://flintlib.org/doc/ulong_extras/n_is_prime_pocklington.html). We observed zero composite splits among the sign matches. The argument does not need a statistical primality test.

**Odd-order check.** Remove every power of 3, 5, 7, 11 and 13 from $k$ to leave $d$. For an eligible prime, $R^d=-1$ exactly when the odd component of the order divides $d$. This avoids mistaking removal of a single factor of 3 for removal of its entire power, a failure mode of the [earlier cubic test](RECOMBINATION.md). Across both rounds, 2,143,917 of 6,318,735 eligible primes passed. Under the uniform odd-component model the sum of the conditional probabilities $d/k$ is 2,143,599.04. This checks a coarse consequence of the model. It cannot validate the rare event $R=-1$. Computing $R$ already tests the target, so the extra powers belong in diagnostics only.

**A counterexample from the new search.** In row 38-center-3 at zero-based position 2674, $k=171753996253049193$ and $q=47211378999305780749708296193$. This prime passes with $d=k/3=57251332084349731$, but $R=29287825839396247870751512869$, so $q$ does not divide $F_{33}$. A small analogue at index five is $15233=103^2+68^2=119\cdot2^7+1$. Its odd order part is 17. Removing the factor 7 from 119 retains the sign, yet $2^{32}\bmod15233=7713$.

## Closing the loop on known factors

For $7\le e\le16$ and $q\le8,000,000$, the complete reverse check matched the ordinary sieve's **8,398 primes**, point for point. Trying every $5\le n\le e-2$ found seven factors in the window.

| $n$ | Divisors recovered |
| ---: | --- |
| 5 | 641 and 6,700,417 |
| 6 | 274,177 |
| 9 | 2,424,833 |
| 11 | 319,489 and 974,849 |
| 12 | 114,689 |

For each hit, let $S=2^{2^{n-1}}$ and try the two rotations $(1+iS)(x\pm iz)^2/q$. Exactly one gave integral coordinates for each of the seven. Taking absolute values $u,v$, we verified $u^2+v^2=F_n$, $u,v>1$ and $\gcd(F_n,u+Sv)$ equal to the original factor or its complement. Both $641=25^2+4^2$ and $6700417=409^2+2556^2$ returned the same unordered pair $(20449,62264)$. The test at 274177 returned $(1438793759,4046803256)$. This checks the return path. The rotation requires a hit first.

## Other lines of reasoning checked

| Source from the folder | What follows for this project |
| --- | --- |
| [A318291](https://github.com/lefttosolve2/open-math-agents/blob/2ef57e57214636d1d780d6f064b84a3d924b6ea1/proofs/oeis-a318291.lean#L6-L35) and [A210529](https://github.com/lefttosolve2/open-math-agents/blob/dd87d3ab32f6590b9f3029e83e6417c8779eb1fc/proofs/oeis-a210529.lean#L8-L22) | A residue cover or tailored progression can filter candidate parameters. A fixed finite set of prime divisors cannot cover infinitely many classical Fermat numbers because they are pairwise coprime. |
| [A242076](https://github.com/lefttosolve2/open-math-agents/blob/2d1983793a9bb97811975e5d510152a7b57ab418/proofs/oeis-a242076.lean#L4-L6) | The factorization uses an exponent congruent to 2 modulo 4. Our exponent $2^{33}$ is 0 modulo 4. No direct factorization results. |
| [A285052](https://github.com/lefttosolve2/open-math-agents/blob/034a8b9b53790dc9e4ce03924fab9f9f3f7f9c19/proofs/oeis-a285052.lean#L46-L89) | A nontrivial idempotent modulo $F_n$ would give a gcd split. Building one by CRT already needs the unknown components. |
| [A179524 · claim 1](https://github.com/lefttosolve2/open-math-agents/blob/cf4984eea9774449e19f0c321e964c2582453d19/proofs/OeisA179524.conjecture1.lean#L26-L36) | The split form there has coefficient 5. Representability by that form has no established implication here for the odd order of 2. |
| [A354672](https://github.com/lefttosolve2/open-math-agents/blob/6978b343323476572537d85b300b17276bb48f5f/proofs/oeis-a354672.lean#L7-L14) | Pell units can organize repeated parameterizations, as in our [torus](TORUS.md). A move preserving the norm may repeat the same divisor. |
| [MO 261481](https://github.com/lefttosolve2/open-math-agents/blob/f990aa0d4f6929c133e5808ced36a358843d060a/proofs/mo-261481.lean#L36-L50), [MO 338405](https://github.com/lefttosolve2/open-math-agents/blob/7c536dedceee1b4d860ec7632d8be331ad23023d/proofs/mo-338405.lean#L25-L61) and [MO 380103](https://github.com/lefttosolve2/open-math-agents/blob/35749d24eb1e1be2dcec80f9680f26759aed9c0c/proofs/mo-380103.lean#L109-L117) | Radix encoding, bounded determinant estimates and support versus rank are useful for the [piecewise-periodic argument](BLOCKS.md). The strongest transfer would require proving extra dependencies for rows coming from two-dimensional dot products. Generic support bounds alone do not improve our incidence minor bound. |

**Next priority.** For sparse $F_{33}$ factor hunting, keep the centered $e=38$ construction and $e=36$ as a control. Use fresh intercepts and measure actual cost including the search for admissible intercepts. The tested $e=38$ slope still mixes order valuations. The next mathematical question is whether the 16th and 32nd power characters can be controlled by an additional inexpensive condition without breaking the line sieve. At $e=38$, eligibility requires 2 to be a 16th power and not a 32nd power. The $16\mid z$ test guarantees only an eighth power. For exhaustive coverage or simultaneous work on several indices, keep the original contiguous worker. The new measurements concern only $F_{33}$.

## Reproducibility

- Across 75 rows of $2^{22}$ positions, **314,572,800** positions were screened, **35,256,754** underwent both the Montgomery and GMP Fermat tests, and **zero** produced a divisor. The total excludes repeats. The external search limits and known factor tables were refreshed and matched the earlier snapshot. These local samples may overlap other researchers' work. No reservation was made.
- The driver builds the worker against the original arithmetic from scan.cpp. The pilot uses row indices 0–2. The independent holdout uses indices 3–5. All run parameters, filter counts, checksums, weights, individual CPU times and medians are in the receipt. The worker time includes its sieve setup. Python adds the parameter selection cost. Compilation, launching the process, diagnostic powers and external verification are outside this comparison. The aggregate rate divides the total by the sum of the three per-row medians.
- The audit reconstructs the strike masks using the discriminant $-4J^2H^2$, comparing every bit. A second worker advances $k$ by finite differences and uses base 4 and GMP powers. It matched each terminal checksum, hit count, eligible count, split count and odd-order count. Both programs use GMP. The primary worker also performs its own Montgomery squarings. The agreement digest is **8fb8196fc655a7fab6ca454484661de686f080b16ad9ecd4b441da369a99b0b4**.
- [Lines.lean](../../formal/fermat-hunt/Lines.lean) adds ten axiom-audited declarations, covering the norm and modular identities, half-step, order implication, inherited congruence, base digits, discriminant and conditional primality criterion. The reciprocity input, software, large outputs and heuristic remain outside Lean. All 48 declarations from the three Fermat files passed the checker.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
