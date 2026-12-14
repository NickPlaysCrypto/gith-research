# From one repeating block to several, with scattered errors

**Proof for review, outside Lean.** This extends the [signed argument](SIGNED.md). The algebraic tools needed here are proved in that note. These are restrictions on a hypothetical second point. There is no assertion that such a point exists, or that the bounds are optimal or new.

## A concrete consequence for $F_{33}$

Pad each coordinate of a nontrivial positive point to $2^{32}$ binary digits and write one above the other. Fix any period $1\le p\le2,000,000$. The two rows may use different bit patterns.

* **Restarts.** You cannot divide the columns into eight or fewer contiguous pieces such that, within each piece, both rows repeat with period $p$. At a cut both patterns can restart arbitrarily. Pieces need not be multiples of $p$ in length.
* **Scattered errors.** You cannot obtain these two rows from two length-$p$ patterns repeated across the whole width by changing at most seven columns anywhere. A change can affect either or both bits.
* More generally, if there are $k$ aligned pieces of that kind and $r$ additional changed columns, one must have $k+r\ge9$. At period one the same proof gives $k+r\ge25$.

Here is the reason. A periodic fragment becomes a difference of two bounded integers at its endpoints after multiplication by $2^p-1$. This turns a question about billions of digits into a restriction on the number of exponent positions in a two-dimensional vector sum.

## Vector bound

Put $m=2^{n-1}$, $S=2^m$, $N=S^2+1$ with $n\ge2$. Let $x^2+y^2=N$ with $x,y>1$. Suppose $d$ is a positive integer coprime to $N$, and

$$
d(x,y)=\sum_{j=0}^{q} V_j 2^{e_j},\qquad
e_0=0,\qquad e_q=m,\qquad V_j\in\mathbb Z^2,\quad \|V_j\|_\infty\le d.
$$

Allow zero vectors and coincident exponents. Put $M=(q+1)(q+2)/2$. Then

$$
\boxed{\displaystyle m\ \le\ q\,2^{q-1}\left\lceil\log_2(4Md^2)\right\rceil .}
$$

**Step 1.** Expand the squared vector norm and subtract $d^2(1+2^{2m})$, absorbing the subtractions into the two endpoint diagonal coefficients. This gives a zero sum of at most $M$ terms $c_{ij}2^{e_i+e_j}$ with signed integer coefficients of absolute value at most $4d^2$. Indeed an off-diagonal coefficient is $2V_i\cdot V_j$. Discard coefficients that vanish. Keep the exponents $e_1,\ldots,e_q$ variable, even if some presently coincide.

Partition the remaining terms into minimal nonempty zero sums. Within a group, any consecutive exponent gap $g$ satisfies $2^g\le4Md^2$. For a positive gap, let the last exponent below it be $a$. The lower partial sum is nonzero by minimality, divisible by $2^{a+g}$ because the upper terms are, and has absolute value at most $4Md^2 2^a$. This also bounds the zero gaps.

Record the differences of consecutive exponents in each group as linear equations. Each row is the difference of two sums of up to two basis vectors. Every right side lies between zero and $\lceil\log_2(4Md^2)\rceil$.

**Step 2.** The variable $e_q=m$ must be fixed by those equations. Suppose an integral null direction $w$ has $w_q>0$, after clearing denominators and changing sign if necessary. Take $w_0=0$. Replace $V_j2^{e_j}$ by $V_j2^{e_j} T^{w_j}$ and call the two components $X,Y$. Because all terms in a group acquire the same power of $T$, we obtain

$$
X^2+Y^2=d^2(1+S^2T^{2w_q}).
$$

Zero coefficients are harmless, including at the two endpoint diagonals where the subtractions have the same slopes as the diagonal terms. As in [the signed proof](SIGNED.md), real squares at the extreme powers show that $X,Y$ are integer polynomials of maximum degree $w_q$. The same irreducibility argument there, now with exponent $w_q$, shows that

$$
X+iY=\lambda(1\pm i S T^{w_q}),\qquad \lambda\in\mathbb Z[i],\quad |\lambda|^2=d^2 .
$$

Evaluate at $T=1$ and multiply by $1\mp iS$. It follows that $d\mid N\lambda$ in the Gaussian integers. Since $\gcd(d,N)=1$, both components of $\lambda$ are divisible by $d$. Its quotient by $d$ is a unit, and $(x,y)$ is trivial, a contradiction. This coprimality step is essential.

**Step 3.** Choose a basis of columns containing the last column and corresponding independent rows as in [the determinant argument](SIGNED.md). This is possible by Step 2. If the rank is $\rho$, the numerator in Cramer's rule for $m$ has at most $\rho$ terms, each bounded by $2^{\rho-1}\lceil\log_2(4Md^2)\rceil$, and the denominator has absolute value at least one. Since $1\le\rho\le q$, this gives the vector bound.

## Apply the bound to words

Let $d=2^p-1$ and $p<2^n$. It is coprime to $N$ by the exact order of 2 modulo each prime divisor of $N$. In one row let $B$ be the integer spelled by a length-$\ell$ fragment with period $p$. The infinite continuation is $A/d$ in binary for some $0\le A\le d$. Thus

$$d B=A2^\ell-C,\qquad 0\le C\le d.$$

The inclusive upper bound covers continuations ending in ones. Fragments shorter than $p$ have arbitrary completions. After shifting each fragment into place, contributions at internal cuts are differences of numbers in $[0,d]$. Each of the $k+1$ boundary vectors has both entries of absolute value at most $d$. A changed column adds one more vector with entries from $\{0,\pm d\}$ at the corresponding exponent. Thus $q=k+r$ even when an error sits on a boundary, since repeated positions are allowed.

For $F_{33}$, $q\le8$ implies $M\le45$. For $p\le2,000,000$ the ceiling is at most $4,000,008$. Thus

$$m\le 8\cdot2^7\cdot4,000,008=4,096,008,192<4,294,967,296,$$

a contradiction. With $p=1$ and $q\le24$ the ceiling is at most 11, and $24\cdot2^{23}\cdot11=2,214,592,512<m$. The same construction allows different periods on different pieces or rows if one takes a common multiple of the odd denominators, scaling both endpoint coefficients accordingly. For instance, the first bound still works when the **sum of the distinct periods** is at most two million, using a product for $d$.

## Small checks and a limit

The audit builds the actual endpoint coefficients on nine divisor-derived points, checks the bound for decompositions at several periods, and tests patterns obtained by repeating each first block before correcting mismatched columns. Examples follow. Each entry is the number of aligned pieces using the longest valid prefix at each restart, followed by the columns that differ from the repeated first blocks in the separate error experiment. The latter count need not be minimal.

| Index | $p=1$ | $p=3$ | $p=7$ |
| ---: | ---: | ---: | ---: |
| 5 | 10 / 11 | 5 / 8 | 3 / 9 |
| 6 | 24 / 23 | 10 / 23 | 5 / 20 |
| 9 | 182 / 184 | 74 / 187 | 34 / 197 |
| 18 | 98,283 / 98,332 | 39,260 / 98,332 | 17,875 / 98,468 |

For example, the recovered $F_5$ point $(20449,62264)$ gives these five aligned pieces at $p=3$. In the first piece the fourth column repeats the first in both rows. The fifth column breaks that rule, so a fresh piece starts there. A fragment of three or fewer bits fits any period-three rule with the appropriate starting bits.

~~~text
x   0100 | 111 | 1111 | 000 | 01
y   1111 | 001 | 1001 | 110 | 00
~~~

Greedy segmentation is minimal at fixed $p$ because deleting any initial columns of a legal piece leaves a legal piece. These controls test the encoding. They do not verify the proof or predict the density of $F_{33}$ points. This bound still permits a very short description relative to the word length.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
