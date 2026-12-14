# A Clifford torus and a four-coordinate Fermat divisor generator

On December 11, 2026, we checked 18,198 additional potential divisors of $F_{33}$ in two sparse samples. There were **1,148 primes**. Each satisfied both power-residue conditions from the [previous experiment](RECOMBINATION.md). No divisor was found. The normalized geometry supplies a map of directions, and integer arithmetic supplies a way to generate new points. This is an application of known mathematics. No priority claim is intended.

## Two circles for each candidate

Suppose $q=x^2+Y^2=A^2+27B^2>0$. Subtracting the two expressions gives a three-dimensional cone of signature $(2,2)$ in four real coordinates. Rescale the fourth coordinate by $\sqrt{27}$, then normalize the whole vector by $\sqrt{2q}$. The first two and last two coordinates each have length $1/\sqrt{2}$. The resulting locus is the [Clifford torus](https://webapps.math.uci.edu/~vmm/Surface/clifford_torus/clifford_torus.html) in the unit three-sphere in $\mathbb R^4$.

The angles are $\theta=\arg(x+iY)$ and $\phi=\arg(A+i\sqrt{27}B)$. The stereographic display uses $(\cos\theta,\sin\theta,\cos\phi)/(\sqrt{2}-\sin\phi)$. Its apparent point density depends on the projection. Rotating the view can make clusters look bigger. A continuous rotation need not preserve integer coordinates. Keep $q$ with each point because normalization removes scale. For fixed integer $q$ only finitely many lattice points qualify.

**Why a straight line is the wrong search.** A rational plane contained in the cone would project injectively to $(A,B)$, since $A=B=0$ forces $x=Y=0$. It would give a rational matrix $T$ with $T^tT=\operatorname{diag}(1,27)$, hence $\det(T)^2=27$, impossible over the rationals. That rules out rational projective lines on this quadric. The real torus alone cannot identify valid arithmetic moves.

## A third direction from the same point

Use the [twelfth cyclotomic field](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf#page=13) $\mathbb Q(i,\sqrt3)$. For integers $a,b,c,d$ put $z_\pm=a+ib\pm\sqrt3(c+id)$. The two products $z_+z_-$ and $z_+\overline{z_-}$ have equal absolute value. Writing out the products and the individual lengths gives

$$
\begin{aligned}
x&=a^2-b^2-3c^2+3d^2, &Y&=2(ab-3cd),\\
A&=a^2+b^2-3(c^2+d^2), &Z&=2(ad-bc),\\
M&=a^2+b^2+3(c^2+d^2), &P&=ac+bd,\\
q&=x^2+Y^2=A^2+3Z^2=M^2-12P^2.
\end{aligned}
$$

Require $3\mid Z$ and put $B=Z/3$. The last expression is a hyperbola. Multiplication by $2+\sqrt3$ sends $(a,b,c,d)$ to $(2a+3c,2b+3d,a+2c,b+2d)$. It scales the complex factors by reciprocal positive numbers, leaving $x,Y,A,Z$ unchanged. This supplies infinitely many encodings of each nonzero input point. It sends $(M,P)$ to $(7M+24P,2M+7P)$.

The log ratio $s=\log((M+2\sqrt3P)/\sqrt q)$ increases by $L=\log(7+4\sqrt3)$. Thus the lifted data carry an extra periodic coordinate $\chi=2\pi s/L$ modulo $2\pi$. Together with the two angles this gives a map to a three-torus. The input quadruple matters for the extra coordinate. For a search, choosing $-L/2\le s<L/2$ would keep one member of each orbit of this unit. Other symmetries may still duplicate $q$. The test run checked uniqueness directly.

## Generate candidates by matching two pairs

torus.cpp works in the original four integer coordinates. It uses $e=35$ with $v_2(Y)=2$, or $e=36$ with $v_2(Y)=3$. It requires $q=1+2^e k$ with odd $k$, $3\mid k$, $9\nmid k$, and $3\mid Z$. The [quartic and octic criteria](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=18) give $v_2(\operatorname{ord}_q(2))=34$ for a prime in either row. The [cubic criterion](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10) makes the order prime to 3. Write it as $2^{34}u$. The target still requires $u=1$.

Let $N=M^2-12P^2$ and $H=2^{18}$. For $v=(a,b,c,d)$ the integer vector $g=\nabla N(v)/4$ is

$$g=(aM-6cP,bM-6dP,3cM-6aP,3dM-6bP).$$

Expanding $N(v+Hh)$ leaves $N(v)+4H g\cdot h$ modulo $2^{37}$, since the quadratic error has a factor $2H^2$ and all higher powers vanish too. This is exact at the required precision.

1. Use 512 seeded starting points per exponent. Choose the low bits of $b,c,d$ to set the required valuation of $Y$ and start with $a=1$. The norm is 1 modulo 16. The first component of $g$ is odd. For $j=4$ through 19, adding $2^{j-2}$ to $a$ toggles bit $j$ of the norm when needed.
2. For offsets in $[-40,39]^4$, match the first two terms of $g\cdot h$ against the complement from the last two. The target is $(1+2^e-N(v))/2^{20}$ modulo $2^{e+1-20}$. Each grid needs two lists of 6,400 pairs plus any matches.
3. Recompute the full norm, require $2.04\times10^{18}\le k<4.08\times10^{18}$ and apply the conditions at 3. The previous sample ended below this window. This is sparse coverage with deliberate restrictions on the coordinates.

The 1,024 grids describe 41,943,040,000 offset tuples. The linear equation produced 479,690 matches, and 1,023 grids contributed final outputs. Count **only 18,198 distinct candidate divisors**.

| $e$ | Directly checked | Prime | Both conditions | $u=1$ |
| --- | ---: | ---: | ---: | ---: |
| 35 | 14,062 | 898 | 898 | 0 |
| 36 | 4,136 | 250 | 250 | 0 |

The smallest odd order component was 2,543,295,152,377,801. Its prime was 83,104,995,182,917,042,614,061,498,369. The odd component provides a failure certificate in this computation. Its numerical size does not measure progress toward a future hit.

### Performance and a falsifiable angle test

Median local CPU times including process launch, writing to the null device, were 0.034136 seconds for 18,198 outputs across nine runs of the new generator and 2.434 seconds for 1,666 outputs across three runs of joint.cpp. This is about 533,100 versus 684 outputs per CPU second. The windows and sample definitions differ. The ratio of about 779 measures the two specific generators only. It excludes primality, order certification and independent replay. The earlier optimized contiguous sieve was much faster per raw position. Retain it for ordinary coverage.

Of the 290 primes with $5\mid k$, 42 had $5\nmid u$. To test whether location predicts this distinction, restrict to the 235 primes with exactly one factor of 5 in $k$. Use trials 0–255 for training (22 positives among 109) and 256–511 for evaluation (19 among 126). Score by the dot product with the difference of positive and negative training centroids. The coordinates were $\cos 2\theta$, $\cos 2\phi$, $\cos 4\theta$, $\cos 4\phi$ and $\cos 2\theta\cos 2\phi$.

The held-out area under the ROC curve was **0.489**. Random ranking gives 0.5. The central 95% of 10,000 label shuffles within exponent on that test set ran from 0.357 to 0.642. Adding $\cos\chi$ and $\cos 2\chi$ as an exploratory follow-up on the same split gave 0.440. Neither result justifies discarding points by angle. The data and models are small. The calculations are local in runs/fermat-geometry/angles.py and third.py.

**Next experiments.** Use exact congruences on the pair lists to avoid expensive checks on obvious composites. For each odd prime $p$ dividing $k$, the condition $2^{(q-1)/p^{v_p(k)}}=1\pmod q$ exactly excludes $p$ from the order for prime $q$. At 5, seek a cheaper way to impose it during generation. Benchmark against direct modular powers and the ordinary sieve, with all setup costs included. Separately, test reducing representatives by the unit on larger boxes. None of these factor methods supplies a primality certificate for $F_{33}$.

## Reproduce

The Python audit recovers the starting points, computes increments by direct differences and pairs $(a,c)$ against $(b,d)$. It reproduced the full set and separately scanned a small box by brute force. Every emitted row passed exact integer checks, a duplicate check and independent base-2 and base-4 powers. The earlier Lucas and SymPy routines checked the primes and orders. Grid SHA-256 is `3806d37e1df14691080492ce6d233af63511af91b279be162d358271d71f3f9e`.

[Lean](../../formal/fermat-hunt/Checks.lean) checks both norm equalities, the unit action and the polynomial expansion. All 22 declarations passed the H1 axiom audit. The numerical search, the cited reciprocity theorems and the statistical test are outside these formal checks.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
