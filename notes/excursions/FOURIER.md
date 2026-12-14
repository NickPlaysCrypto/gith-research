# The same obstruction yields a Fourier representation

13 December 2026 · [Rank proof](RANK.md) · Prediction · Data · Whole family · Proof draft

Use the two excursions at slope $1/5$ of [Rank](RANK.md). Write $m=\min(h,p)$, $d=h-p$, $\rho=s q^3$ and
$$
 K_{hp}=\rho^{-(h+p)/2}P(h,p).
$$
The previous scaling is exactly this one since $(sq)e^{\delta/2}=\sqrt{\rho}$. In particular $K_{hp}=\exp(-\delta|d|/2+E_{hp})$ with $|E_{hp}|\le157$.

## 1. Separating the two ends

There is a sequence $k_d>0$ such that
$$
 K_{hp}=k_{h-p}+O\left(e^{-\delta|h-p|/2}\,2^{-m/2}\right),\qquad
 e^{-157-\delta|d|/2}\le k_d\le e^{157-\delta|d|/2}.
$$
The constant in the error is uniform in $d$. Here are details of the limit, since a bounded error alone would not imply it.

Compare two minimum heights $m'\ge m$ with the same signed difference $d$. Use the same rectangle deletion order as in the rank proof and subtract each cell's reference log cost as it is removed. In the first slab of width four, put $b=\lfloor m/2\rfloor$. Compare rows $1,\ldots,b$ from the bottom without translating. Previously removed columns agree up to the shorter top. The first possible difference at row $u$ is at distance at least $m+1-u$. Thus the sum of the log differences here is $O(2^{-m/2})$.

Compare the top $m-b$ rows after translating by $m'-m$. The two deletion histories agree down to the shorter bottom in these coordinates. The sloping boundaries can differ, but the distance to either cut at row $u$ of the shorter slab is at least $u$ by the score argument. So the sum of differences is bounded by a constant times $\sum_{u>b}2^{-u}$. The longer slab may have unmatched middle rows. Their reference-subtracted log costs sum to $O(2^{-b})$ by the two-end estimate in [Rank §2](RANK.md), since they are at least $b$ rows from either end.

For the width-two slab of length $|d|$ align its bottom with the top of the first slab in both graphs. The previous slab deletions differ only beyond the shorter bottom. At upper row $u$ their effect, including changes in the original sloping cut, costs $O(2^{-m-u})$. The sum is uniform in the length of that second slab.

Finally convert the rectangles to the actual path. First restore the two extra B vertices at the top of their respective rectangles. Use the inverse single-site deletion ratios in the graphs with those vertices restored. Then delete the seven bottom sites including the terminal A. Compare the two top corrections after translation and the bottom corrections without translation. For top corrections the bottom discrepancies are at distance at least $m$, and for bottom corrections the top discrepancies are at distance at least $m$. The same single-site estimate applies to these finitely many terms. This proves $|E_{hp}-E_{h',p'}|=O(2^{-m/2})$ along a common difference. Exponentiation gives the claim.

## 2. A Toeplitz matrix and a summable remainder

For either $a=1$ or $a=2$, using **entrywise powers**, set $r_{hp}^{(a)}=K_{hp}^a-k_{h-p}^a$. Then
$$
 \sum_{h,p\ge1}|r_{hp}^{(a)}|<\infty.
$$
Indeed sum the two geometric bounds in $m$ and $|d|$. The remainder is trace class on $\ell^2$ by decomposing it into matrix units of trace norm one. The constant-diagonal part has an analytic Laurent symbol
$$
 f_a(w)=\sum_{d\in\mathbb Z}k_d^a w^d,\qquad
 e^{-a\delta/2}<|w|<e^{a\delta/2}.
$$
This is a half-line Toeplitz operator. Fourier multiplication describes its bilateral version, followed by projection for the half-line. No symmetry $k_d=k_{-d}$ is assumed. The rescaling is entrywise and unbounded in height, so this is not a claim of bounded similarity of operators.

For instance, the physical squared sum over the two heights has the exact representation
$$
 \sum_{h,p\ge1}P(h,p)^2
 =\frac{\rho^2}{1-\rho^2}\sum_{d\in\mathbb Z} k_d^2\rho^{|d|}
 +\sum_{h,p\ge1}\rho^{h+p}r_{hp}^{(2)} .
$$
The first sum is the Poisson average of $f_2$ at radius $\rho$ and angle zero. It sums the common height geometrically. Determining the symbol and summing the endpoint correction are separate tasks. Neither is assumed to vanish. The full angular problem has additional shapes and signed channels.

## 3. Independent prediction of the shift

The claim gives $P(h+1,p+1)/P(h,p)\to\rho$. shift.py uses the height-13 transfer for $F$ and $C_{13}$. Compare $C_{13}q^{14}$ with the unrestricted slit $s$ by the distances $27,28$ to the omitted half-plane from A and B. The absolute log difference is at most $e=6(2^{-27}+2^{-28})$. Using $1-e$ and $1/(1-e)$ as factors gives the outward interval
$$
 0.00755381763<\rho<0.00755381865.
$$
Direct path calculations test this without inserting $q$ or $s$ into the path weights. Observed relative deviations at minimum height one range from 0.29% to 2.60% across $d=-2,0,2$. At minimum height 12 each interval is within $\pm0.0034\%$, passing the 0.1% test. At fixed recursion depth the interval width grows with the number of multiplied factors. These data test a predicted limit and do not measure its asymptotic convergence exponent.

## 4. Summing this entire family directly

Increasing either height by one adds exactly four vertices to the deleted set. These contain two disjoint edges, the cell edge of the new top in the first column and the vertical edge from the new A to the B immediately below in the second column. Each matching outside the four vertices extends by at least four choices. Thus $P(h+1,p)$ and $P(h,p+1)$ are at most $P(h,p)/4$. For the squared sum, bound the uncomputed tail past a square of side $B$ by multiplying each last-row or last-column entry by $16/15$ and the corner by $(16/15)^2$ for the upper bound. For the lower bound discard the omitted entries.

family.py uses depth-21 local bounds, includes the factor $2/F_1$ for reflection and the first tie at $1/5$, and checks the overlapping depth-20 entries. At $B=5$ the tail estimate was $3.31\cdot10^{-18}$ or less, missing the chosen relative target of $10^{-10}$. At $B=6$ the tail is below $1.98\cdot10^{-20}$. The resulting interval is
$$
 1.4835446530\cdot10^{-8}
 \le \frac{2}{F_1}\sum_{h,p\ge1}P(h,p)^2
 \le 1.4835493779\cdot10^{-8}.
$$
The remaining width comes mostly from the finite depth. This is one positive subfamily within $D$, already partly present in the length sum. It must not be added a second time.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
