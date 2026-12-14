# Why the first five Fermat numbers are forced to be prime

[Lean proof](../../formal/additional/Descent.lean) · Kernel and axiom checks · Exceptional role of 641 · Limits of fixed formulas · Replay

**There is an exact transition at F₅.** Two unconditional bounds exclude every possible proper prime factor through F₄. They first permit one at F₅, and give it exactly one possible exponent. This explains why the initial run lasts at least five terms. Euler’s factor 641 ends the run. The bounds leave room for a later prime.

Write $L=2^n$, $N=F_n=2^L+1$ and $H=L/4=2^{n-2}$ for $n\ge2$. For a positive integer $m$, $v_2(m)$ counts the factors of 2 in $m$.

## 1. The two bounds

If $1<q<N$ divides $N$, write $q=1+2^s a$ with $a$ odd. Then

$$\boxed{n+2\ \le\ s\ <\ 2^{n-2}.}$$

The lower bound for primes is [Lucas’s theorem, Theorem 2.2 in Conrad](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermat-numbers-and-factors.pdf#page=1). Products preserve the congruence. The strict upper bound below works directly for every proper divisor, including composites. I verified it in Lean. I have not established publication priority.

| $n$ | Minimum $s$ | Maximum $s$ | Possibilities |
|---:|---:|---:|---|
| 2 | 4 | 0 | None |
| 3 | 5 | 1 | None |
| 4 | 6 | 3 | None |
| 5 | 7 | 7 | Only 7 |
| 6 | 8 | 15 | 8 values |
| 33 | 35 | 2,147,483,647 | 2,147,483,613 values |

$F_0=3$ and $F_1=5$ are immediate. A composite integer must have a proper prime factor. The empty intervals force $F_2,F_3,F_4$ to be prime without trial division. At the very first opening,

$$F_5=4,294,967,297=(1+5\cdot128)(1+52,347\cdot128)=641\cdot6,700,417.$$

Both factors attain the upper limit. The earlier Gaussian search on $F_{33}$ examined exponents 35 and 36, near the lower edge. The upper bound leaves those searches intact.

## 2. Why the upper bound holds

The proof adapts [Vieta jumping](https://mathoverflow.net/questions/289572/underlying-structure-behind-the-infamous-imo-1988-problem-6), a descent technique for quadratic equations. It works for $2^L+1$ whenever $4\mid L$ and $3\nmid L$.

**First carry.** Put $M=2^s$ and suppose $q=Mx+1$ with $x$ odd. Its cofactor must be $My+1$ because $s<L$ and both factors multiply to 1 modulo $M$. Both $x,y$ are positive. Expanding gives

$$2^L=M^2xy+M(x+y).$$

Thus $2s\le L$ and $M\mid x+y$. Write $x+y=Mk$. Then $2^{L-2s}=xy+k\ge x+y-1+k\ge M$, using $(x-1)(y-1)\ge0$. In particular $3s\le L$. Eliminating $y$ gives

$$x^2+2^{L-2s}=k(Mx+1).$$

**Convert to a conic.** Suppose $4s\ge L$. Set $Y=2^{L-3s}$ and $T=2^{4s-L}$. Then $TY=M$, $Y\ge2$ because $3\nmid L$, and $T=1$ or $T\ge16$ since $4\mid L$. We have

$$x^2+TY^2=k(TxY+1),\qquad \gcd(x,Y)=1.$$

**Descend.** The two other-root operations are

$$x\longmapsto kTY-x,\qquad Y\longmapsto kx-Y.$$

Each preserves the equation and the gcd. Neither new coordinate can be negative while both old coordinates are positive. For instance, $x>kTY$ gives $x(x-kTY)\ge x>k$, contradicting $x(x-kTY)=k-TY^2$. The other case follows from $TY(Y-kx)=k-x^2$. One move strictly decreases the sum. Otherwise $2x\le kTY$ and $2Y\le kx$, so $x^2+TY^2\le kTxY$, impossible.

A coordinate must reach zero. Coprimality forces the other coordinate to be 1. If $T$ is even, $x$ stays odd, so the endpoint is $(1,0)$. If $T=1$, either endpoint gives the same conclusion. In every case $k=1$.

**The last contradiction.** When $T=1$, $x^2+Y^2-xY=1$ contradicts $Y\ge2$, since $4=(2x-Y)^2+3Y^2$. Otherwise put $d=T-2$. Starting from $(1,0)$ and reversing the moves with $k=1$ preserves the alternatives

$$Y=0\bmod d \quad\text{or}\quad x=Y\bmod d.$$

Indeed $Y\mapsto x-Y$ interchanges the two alternatives, while $x\mapsto TY-x$ leaves each intact since $T=2\bmod d$. The second is impossible at the original point since $x$ is odd, $Y$ even and $d$ even. The first would make $d$ a divisor of a power of two. But $d\ge14$ and $d=2\bmod4$, so $d$ has an odd factor greater than one. This proves $4s<L$.

Both hypotheses on $L$ matter. For $L=12$, the divisor 17 defeats the strict bound. For $L=10$, the divisor 41 does too.

## 3. What repeated squaring reveals

Call $j$ a level with a root if some $a$ satisfies $a^{2^j}=-1\bmod N$. One root exists uniformly. Set $u=2^{L/2}$, so $u^2=-1\bmod N$. For $n\ge2$,

$$B_n=u-1,\qquad B_n^2=-2u,\qquad B_n^{2^{n+1}}=(-2u)^L=-1\bmod N.$$

This always gets to level $n+1$. What happens higher up is sharply different.

- **Prime.** The group of nonzero residues is cyclic of order $2^L$. Roots exist at every level through $L-1$.
- **Composite.** For every integer $a$ and every $j\ge H-1$, even $\gcd(a^{2^j}+1,N)=1$. Any common prime would have $2^{j+1}\mid p-1$ by the exact order of $a$ modulo $p$. That contradicts the upper bound.

Consequently, throughout $H-1\le j<L$, one common prime factor for even one base proves $N$ prime. An equivalent question at the first level of that interval, for $n\ge5$, is whether

$$\boxed{z^{\,2^{H-n-2}}=B_n\bmod N}$$

has a solution. A solution reaches $-1$ at level $H-1$. Conversely, in a prime field $B_n$ has order $2^{n+2}$, so its exponent relative to a generator is divisible by $2^{L-n-2}$. This suffices to extract the indicated roots. This fixed-target reformulation follows from the group argument. The Lean theorem **root_criterion** uses an arbitrary base.

**Sharpness.** For $F_5$ the guaranteed level is 6 and the forbidden range begins at 7. Indeed $65535^{64}=-1\bmod F_5$. Also $\gcd(21^{64}+1,F_5)=641$ but $\gcd(21^{128}+1,F_5)=1$. The stronger guess that every composite fails immediately after the guaranteed level is false. For $F_8$, the integer

~~~text
63545913646228162340468493563142266878487699674414559994417777535208817521639
~~~

squares to $2^{128}-1\bmod F_8$, despite $1238926361552897\mid F_8$. It reaches $-1$ at level 10. This comparison uses direct integer residues.

**Consequence for pseudoprimes.** At a composite $N$, once $j\ge H-1$, the gcd of $a^{2^j}-1$ with $N$ cannot change under further squaring. The new factor $a^{2^j}+1$ is coprime to $N$. This includes multiplicities. In particular, if a positive base ever reaches 1, it reaches 1 by step $H-1$. Compare [Starni, v2, Theorem 1](https://arxiv.org/pdf/2604.25973v2#page=2), which gives step $L-2$ for bases satisfying the Fermat pseudoprime congruence. These step counts refer to the number of squarings. Failure to reach 1 by the earlier checkpoint still allows both a prime and a composite that never reaches 1. There is no fourfold speedup of Pépin’s primality test here.

## 4. What is still missing

The interval opens at $n=5$ and grows. A permissive interval cannot prove that it always contains an actual factor. Equivalently, proving there is no sixth Fermat prime would require excluding the root at level $H-1$ for **every** $n\ge5$. The fixed-formula limit explains why a uniform polynomial in a fixed set of dyadic blocks cannot provide the next root indefinitely, even if infinitely many Fermat primes exist.

The 641 argument isolates why the first explicit factor has an exceptional form. These two additional deductions are written arguments with separate finite checks, outside the Lean certificate. No status of a previously undecided Fermat number has changed.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
