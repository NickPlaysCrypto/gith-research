# Mapping prime divisors of Fermat numbers by order

On December 11, 2026, we checked **409,600 distinct additional positions** beyond the earlier search intervals. Among the 15,650 primes, the order of 2 always had an odd factor greater than 1. None divides any classical Fermat number. We also tested divisibility of $F_{33}$ for every position, including composite candidates. No hit. All eleven original targets remain unresolved.

The two-square construction below is the main lead. It forces the exact power of two required in the order. It gives no control over the remaining odd factor. The method constructs possible **divisors** using two squares. The separate search for a second representation of $F_{33}$ itself remains open.

## What the GRH paper contributes

[Ye Yu's exposition](https://github.com/sdyy1990/riemann-hypothesis/blob/main/GRH_Proof_EN.pdf) states the generalized Riemann hypothesis for Dirichlet $L$-functions in Theorem 1.1 on page 3. Section 2.1 uses weighted prime-power sums in residue classes. The [author's disclaimer](https://github.com/sdyy1990/riemann-hypothesis#readme) describes the text as an unaudited reconstruction. We reviewed its relevance and did not reverify the underlying formalization.

For $q=k2^e+1$ with odd $k$, a progression can specify $q$ modulo $2^{e+1}$. Even granting the theorem, this leaves a second condition. A prime $q$ divides $F_m$ precisely when the multiplicative order $r$ of 2 modulo $q$ is $2^{m+1}$. Indeed $2^{2^m}$ must be the unique element of order 2. So if $r=2^v u$ with odd $u$, we need **both** $v=m+1$ and $u=1$. The PDF's use of Fermat's theorem on page 14 concerns a sum of two squares for an auxiliary prime. The order tests below are independent of GRH.

## Force the right power of two

Write a prime $q$ in our search as $x^2+z^2$ with $x$ odd. The even leg $z$ is unique up to sign. Since $q$ is 1 modulo 16, $4$ divides $z$. By the quartic and octic criteria following [Berndt and Evans, Theorem 3.17, p. 366](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=18), 2 is a fourth power precisely when $8$ divides $z$ and an eighth power precisely when $16$ divides $z$. These equivalences use the congruence of $q$ modulo 16. Since 2 is a square, cyclicity of the multiplicative group gives this map.

| Even leg, with $y$ odd | $v$ | Possible index when $u=1$ | Application to $F_{33}$ |
| --- | --- | --- | --- |
| $4y$ | $e-1$ | $e-2$ | $e=35$ |
| $8y$ | $e-2$ | $e-3$ | $e=36$ |
| Multiple of 16 | at most $e-3$ | at most $e-4$ | $e$ at least 37, further tests needed |

We invert this test in shape_map.py. Choose $z=4y$ or $8y$ and solve $x^2=1+2^e-z^2$ modulo $2^{e+1}$. Start with $x=1$ modulo 4. At bit $j$ from 3 to $e$, adding $2^{j-1}$ to odd $x$ flips exactly bit $j$ of the square among its lowest $j+1$ bits. Add multiples of $2^e$ to reach the first $q$ in this root class above our previous boundary. This samples one root class for each odd $y$ from 1 through 32,767. It leaves gaps.

| $e$ | Sample of 16,384 positions | Prime $q$ | $v=34$ | $r=2^{34}$ |
| --- | --- | ---: | ---: | ---: |
| 35 | Consecutive odd $k$ | 518 | 263 | 0 |
| 35 | $z=4y$ | 640 | 640 | 0 |
| 35 | $z=8y$ | 604 | 0 | 0 |
| 36 | Consecutive odd $k$ | 491 | 118 | 0 |
| 36 | $z=4y$ | 618 | 0 | 0 |
| 36 | $z=8y$ | 645 | 645 | 0 |

Across the two targeted rows, 1,285 primes cleared the first condition versus 381 in the two consecutive samples of equal total size. This 3.37-fold ratio describes the observed intermediate count. The other two rows are negative controls for $F_{33}$. The $e=36$, $z=4y$ row targets $F_{34}$.

### Cost check

A single-core Python 3.14.3 microbenchmark generated each $q$ and tested $2^{2^{33}}$ modulo $q$. We alternated forward and reversed row order across seven repetitions. Median CPU times per 16,384 positions were 33.84 and 36.35 ms for consecutive coefficients at $e=35,36$, and 78.78 and 81.01 ms for their targeted counterparts. This excludes sieving, primality and order certification. Combining these timings and counts gives about **1.05×** as many primes meeting the first condition per CPU second for $e=35$ and **2.45×** for $e=36$. Neither ratio estimates actual discoveries. This motivated a compiled comparison.

bench_shape.py keeps the original C++ Montgomery and GMP checks. It changes candidate generation and the small-prime screen in a temporary copy. The contiguous worker sieves by primes through a million. The sparse version tests odd primes below 20 and primes congruent to 1 modulo 4 below 1,000. A prime congruent to 3 modulo 4 can divide the sum of two squares only if it divides both coordinates. Skipping larger such primes costs some extra modular work. Each division test uses the inverse of the prime modulo $2^{128}$ and a comparison. Python ordinary division and modular powers reproduced both tested counts and checksums.

| $e$ | Contiguous ns per position | Targeted ns per position | Targeted modular checks | Relative first-condition matches per CPU second |
| --- | ---: | ---: | ---: | ---: |
| 35 | 57.79 | 324.16 | 3,409 | 0.43× |
| 36 | 59.65 | 349.49 | 3,383 | 0.93× |

These are Mac CPU medians for three replays of an original ten-million-position tile and fifteen of each targeted 16,384-position row. The last column combines the timing ratio with the corresponding observed count ratio from the table above. An initial version with ordinary trial division through 97 scored 0.36× and 0.80×. We tuned on the same sample. Differences in scale, process overhead, sample composition and run-to-run variation matter, especially near parity at 36. **Keep the contiguous sieve for production.** A natural follow-up is to sieve arithmetic progressions of $x$ at fixed $y$ and measure performance on held-out positions.

## Test the odd part with cubic reciprocity

order_map.py separately takes the first 16,384 odd $d$ with $k=3d^2$ at or past the exclusive local endpoint for each $e$ from 35 through 53. For even $e$, [Fernando, Theorem 4.1](https://ravif.web.illinois.edu/fermat_divisors.pdf#page=4) implies that 2 is a cube modulo prime $q$ exactly when 3 divides $d$. A prime of this form needs 2 to be a cube to divide a Fermat number, because its order must divide the power of two in $q-1$. The restriction excludes an infinite subfamily, but it applies to a sparse set of coefficients.

| $e$ | $d$ | Positions | Prime $q$ | 2 is a cube | 3 absent from $r$ | $u=1$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Even | Multiple of 3 | 49,150 | 2,375 | 2,375 | 178 | 0 |
| Even | Other | 98,306 | 4,773 | 0 | 0 | 0 |
| Odd | Multiple of 3 | 54,611 | 1,618 | 529 | 38 | 0 |
| Odd | Other | 109,229 | 3,368 | 1,117 | 1,117 | 0 |

Being a cube can remove just one power of 3. In the first row, 27 divides $k$, so the two tests differ. Only four of the 178 also had $v=34$. Each still failed the full order check. The odd rows show why extrapolating the even rule would be unsafe.

## How to rank ordinary search intervals

For the previous 40 billion positions, use the midpoint $k$ of each combined interval. Approximate prime density by $2/\log q$ for these progressions. Model 2 as uniformly distributed among the $k2^{e-1}$ squares modulo a prime $q$. Exactly $2^m$ elements of this subgroup have order $2^{m+1}$ when $m+2\le e$. The resulting estimated prime divisors per position are

$$\frac{2}{k\log q}\sum_{m+2\le e}2^{m+1-e},$$

where the sum is over the selected targets. The events for different $m$ are disjoint. See [Fernando, §1](https://ravif.web.illinois.edu/fermat_divisors.pdf#page=1) for the related $1/k$ heuristic and its exceptions. This scheduling model ignores special arithmetic families and has no calibrated error bounds. Do not use it as a sieve or to assign probabilities of primality.

Over all original positions the model predicts roughly $10^{-8}$ prime divisor hits for the eleven targets combined, including $1.45\times10^{-10}$ for $F_{33}$. A zero count is unsurprising. For the next nearby ordinary coefficients, $e=35$ ranks first for $F_{33}$ alone. Across all eleven targets $e=53,49,48$ lead per position. Scaling by the initial Mac worker throughputs puts 53 and 49 within 1% of each other. Refresh published reservations before dispatch. The two ordinary controls here check an additional 16,384 odd coefficients each at 35 and 36. Keep the sparse samples outside any claim of continuous coverage.

## Reproduce and check

Run from the H1 checkout with Python 3.11+ and SymPy 1.14.0. The optional last step also needs Clang and the local GMP prefix.

The workers use a Fermat witness for compositeness and the full Lucas criterion for primality. For each prime $p$ dividing $q-1$, a witness $a$ has $a^{q-1}=1$ modulo $q$ and $a^{(q-1)/p}-1$ coprime to $q$. Thus for each prime divisor of $q$, its predecessor is divisible by the entire $p$-part of $q-1$ for every $p$. This forces $q$ prime. The order is checked by removing prime factors and verifying minimality. The audit uses a separate Newton lift, SymPy candidate and order checks, direct base-4 powers, a duplicate check and 12 known divisors. Every one of the 25 prime-order hashes matched. These are external numerical checks.

| Output | SHA-256 |
| --- | --- |
| map.json | `e4380873909ccb143739d075607659e1beae40b5379669dc7693a666b6d9d775` |
| shapes.json | `694a4d8e0412e1b9332e1dffa390a9b8a28d9230e009cd9ae4cc6499cc4f327d` |
| GRH exposition reviewed | `e069383cc9a0b9e80df75100633c175e79671aafe0f998377ba964b21661715b` |

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
