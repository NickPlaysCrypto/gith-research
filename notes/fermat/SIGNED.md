# Signed powers in a second Fermat representation

**Status.** This is a separate mathematical argument for review. It has no Lean certificate. The [ordinary binary theorem](../../formal/fermat-hunt/Inverse.lean) does have one. We adapted the idea of recording collisions as linear systems in [CirculantOrders](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/CirculantOrders.tex#L190-L255). The carry argument, use of a varying exponent, and estimate below are developed here. We make no claim of priority.

Let $L=2^n$ with $n\ge2$, $S=2^{L/2}$ and $x^2+y^2=1+2^L$ with $x,y>1$. Allow each coordinate to be an arbitrary finite sum of signed powers of two with nonnegative integer exponents, including repeats. If there are $k$ summands in total, then

$$
L\le\left(\frac{k(k+1)}2+1\right)2^{k-1}.
$$

For $F_{33}$ this requires **at least 26 summands**. At $k=25$ the bound is $326\cdot 2^{24}=5,469,372,416<8,589,934,592$. The right side increases with $k$. Cancellation is powerful here. For instance $2^j-1$ has ordinary weight $j$ and a description with two signed terms.

## 1. Keep track of carries

Write $k=r+s$ for the two term counts. Expand $x^2+y^2-1-2^L$ as a signed sum of powers of two. A diagonal entry contributes one term, and each unordered pair of distinct summand positions contributes one term with the exponent increased by one. There are

$$
M=\binom{r+1}{2}+\binom{s+1}{2}+2\le \frac{k(k-1)}2+3
$$

terms since $r,s\ge1$. Partition the multiset into minimal nonempty zero sums by removing one at a time.

In each such block of size $b$, the largest exponent minus the smallest is at most $b-2$. A cancelling pair forces the entire block to be that pair. Otherwise the smallest exponent occurs an even number of times by parity after division by its power of two. Merge two of those terms of the same sign into one at the next exponent. The block remains minimal because any proper zero sum would lift back to a proper zero sum. The span drops by at most one. Induction from size two proves the claim.

One input exponent is zero since one coordinate is odd. Pin that position at zero. The other $k-1$ input exponents together with $L$ give a vector of $k$ variables. Sort each block by its actual exponents and impose the actual differences of consecutive terms in the block, including zero differences. Each exponent is a linear form in the variables with an offset in $\{0,1\}$. Its coefficient vector is a sum of at most two standard basis vectors, allowing repetitions.

Call the resulting equations $Az=c$. Every row is a difference of two such coefficient vectors. In any selection of at most $k$ rows, the sum of the absolute right sides is at most

$$
\sum_{\rm blocks}(b-2)+k\le M-2+k\le k(k+1)/2+1.
$$

Indeed the nonnegative consecutive differences telescope within each block and each affine offset adjustment costs at most one.

## 2. The target exponent cannot vary freely

Suppose a rational null vector of $A$ has a nonzero $L$ component. Scale it to an integer vector $w$ with $w_L>0$, and give the pinned position slope zero. Replace each signed input $\pm 2^{\alpha_j}$ by $\pm 2^{\alpha_j}T^{w_j}$, obtaining Laurent polynomials $X,Y$. All terms in a block have the same slope since the consecutive differences have zero change. Thus each block cancels identically, and

$$X^2+Y^2=1+2^L T^{w_L}.$$

Any lowest negative power in $X$ or $Y$ would contribute a strictly positive coefficient at twice the lowest exponent on the left. So both are polynomials over the integers. The same argument at the top gives $w_L=2d$ with $d=\max(\deg X,\deg Y)>0$.

Over $K=\mathbb Q(i)$, both $1\pm iS T^d$ are irreducible. Here is a proof covering arbitrary $d$, including odd factors. Each root $\gamma$ satisfies $\gamma^d=c_0$ for $c_0=\pm i/S$. Write $d=2^a r_0$ with $r_0$ odd.

* $S$ is a square and neither $i$ nor $-i$ is a square in $K$ (equating the two rational components would require a rational square of $1/2$). Thus both $c_0$ and $-c_0$ are nonsquares. The degree of $\gamma^{r_0}$ over $K$ is $2^a$. To see this, start with $c_0$ and take $a$ successive square roots along that chain. At stage $j\ge1$, an element of degree $2^j$ with minimal polynomial $T^{2^j}-c_0$ has norm $-c_0$, so it cannot be a square in its own field. Each step therefore doubles the degree.
* Let $D=[K(\gamma):K]$ and $z_0=N_{K(\gamma)/K}(\gamma)$. Then $(z_0\overline{z_0})^d=2^{-LD}$. The 2-adic valuation of the rational $z_0\overline{z_0}$ is integral. Thus $d\mid LD$, and $r_0\mid D$ because $L$ is a power of two. Also $2^a\mid D$ by the preceding tower. This gives $d\mid D$ and hence $D=d$.

Now $X+iY$ has degree $d$ and divides $(1+iST^d)(1-iST^d)$. It must be a constant times one of those factors. The constant $X(0)+iY(0)$ is a Gaussian integer of norm one. Evaluating at $T=1$ gives the trivial pair up to signs and order, a contradiction. Every rational null vector therefore fixes $L$.

## 3. Bound the unique value of that coordinate

Let $\rho$ be the rank, between 1 and $k$. The $L$ column is independent of all other columns as a set in the sense that it lies outside their span. Extend it to a column basis, choose $\rho$ independent rows, and set all nonbasis variables to zero. This system has a solution because the original system is consistent and the chosen columns span the column space. Its $L$ is unchanged.

Every $\ell$-row square minor of $A$ has absolute value at most $2^\ell$. Divide each of the selected rows by two. Its positive and negative contributions are averages of two basis vectors each, using the zero vector for missing or omitted coordinates. Thus each scaled row is a convex combination of rows $e_i-e_j$, where $e_0=0$. Every square matrix of the latter rows has determinant zero or $\pm1$. Expand along a row with at most one nonzero entry and use induction, or, if no such row exists, all row sums vanish. Multilinearity gives the bound, including the empty minor.

Apply Cramer's rule to the $L$ column. The denominator is a nonzero integer. Expand the numerator down the column of right sides and use the minor estimate. This bounds $L$ by $(k(k+1)/2+1)2^{\rho-1}$, as required.

**Limit.** This excludes some short expressions. It does not construct a point, prove a factor exists, bound all compressed descriptions, or rule out solutions with 26 or more terms.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
