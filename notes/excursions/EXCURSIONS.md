# Interactions of arbitrarily many excursions

13 December 2026 · Results · Spatial bound · Growth rates · Mathematical draft

## 1. Cutting along a path

Work first in the half-plane $j\ge0$ with both colors. Take a path from a floor A site to another whose successive two-edge steps never decrease the column. Continue it straight on the floor at each end. Enter a column at height $h$ and exit to the next column at height $p$. If $p\ge h$, rise to $p$ then go east. If $p<h$, descend to $p+1$ and take a southeast step. These are the only possibilities. Reversal would reuse a vertex, and a downward step followed by a horizontal exit would reuse its B. Conversely any such height sequence gives a simple path. Exclude the terminal A when assigning sites to columns.

An excursion is a section between consecutive visits to zero with positive intermediate heights. Its width is at least two columns. A column $0\to0$ is straight. Delete the entire path. In each column the counts of surviving lower A and B sites starting at zero are
$$
 (\min(h,p+1),\min(h,p)).
$$
The surviving upper region is the original $j\ge1$ half-plane with a notch removing, from the bottom up, the following A and B counts
$$
 (\max(h,p),\max(p,h-1)).
$$
For a rise, the path uses A and B at all heights $h,\ldots,p$. For a fall it uses A at $p+1,\ldots,h$ and B at $p,\ldots,h-1$. This proves the counts. Horizontal edges connect $B_{i,j}$ to $A_{i+1,j}$. Lower B heights are strictly below the next entry height, upper B heights are at least that entry height. They cannot join opposite regions. Vertical and cell edges cannot cross the deletion either. Every floor return separates the lower pieces.

Number the excursions in order. For $I$ a subset replace all others by straight runs of the same widths. If $R(I)$ is the one-copy partition ratio after this deletion relative to straight deletion, $L_i$ is the matching count of the lower piece and $N(I)$ is the probability that all notch vertices of $I$ are free in the unmodified upper half-plane, we obtain
$$
 R(I)=N(I)\prod_{i\in I}L_i.
$$
Take the identity in finite boxes before passing to local limits. The height-one result is $L_i=\mathrm{Fib}_{2d}$ for $d$ raised horizontal steps. Direct graph tests verified the split on 363 height sequences including successive returns.

A tall notch may cover many vertices. Instead take $T_i$ to be only the path vertices of excursion $i$ on rows $j\ge1$. Simultaneous removal of these vertices leaves the same upper region and separate pieces equal to the lower pieces restricted to $j\ge1$. Thus their joint free probability $N_T(I)$ differs from $N(I)$ by a product of singleton factors. In particular $|T_i|\le2l_i$, where $l_i$ counts two-edge steps of excursion $i$, regardless of its enclosed area.

## 2. Bound that includes the number of possible subsets

Set $N(\varnothing)=1$ and
$$
 U_S=\sum_{I\subseteq S}(-1)^{|S|-|I|}\log N(I).
$$
For $|S|\ge2$ this value is unchanged with $N_T$, $R$, or any multiplication by individual straight or isolated-turn normalizations. Möbius inversion gives
$$
 \log R(\mathrm{all})=\sum_i\log R(\{i\})+\sum_{|S|\ge2}U_S .
$$
No factorization hypothesis enters. This is a connected log difference for prescribed excursions. In a general [cluster expansion](https://arxiv.org/abs/math-ph/0304003), convergence of a sum of clusters needs separate estimates. Here we can bound it directly.

Let $i,j$ be the outer indices of $S$ and $g$ the number of columns strictly between their footprints. For any fixed subset of internal excursions condition on their $T$ sites being free. Compare the conditional log probability of $T_j$ with and without deletion of $T_i$. Reveal $T_j$ one site at a time in identical order. The coordinate $\psi(A_{xy})=2x,\ \psi(B_{xy})=2x+1$ changes by at most one per edge. Each discrepancy is at distance at least $2g+1$. By the degree-three log estimate the difference is at most $3|T_j|4^{-g}$ in absolute value. The same bound applies in the presence of the other deletions.

Taking the internal differences gives $|U_S|\le 2^{|S|-2}3|T_j|4^{-g}$. For span $d=j-i$ there are $d-1$ possible internal indices, each contributing 1 if absent and 2 if used. Since $g\ge2(d-1)$,
$$
 \sum_{\min S=i,\ \max S=j}|U_S|\le 3|T_j|(3/16)^{d-1}.
$$
This is where the count of subsets is absorbed. For a path of $l$ two-edge steps, integer cutoff $b\ge0$ and $0<r<16/3$,
$$
 \boxed{\sum_{d(S)>b}r^{d(S)-b}|U_S|
 \le 6l(3/16)^b\,\frac{r}{1-3r/16}.}
$$
The span counts intervening excursion positions, not the number of elements of $S$.

## 3. Summing over all paths in this geometry

For horizontal displacement $w$ consider the physical squared weight relative to an incoming and outgoing straight slit,
$$
 W^*(P)=[q^wR(\mathrm{all})]^2 .
$$
Here $q$ is the straight incremental probability. To compare with the prefix mass bound, start at a fixed floor A with the straight past deleted. Let $W(P)$ include the terminal A. The product before that last vertex is the probability of removing the finite segment. After that segment is removed compare future straight costs with the all-straight history. Discrepancies are confined to columns strictly before the terminal column. In the $s$th future column counting from one, the A and B distances are at least $2s-1$ and $2s$. The degree-two estimate for a single log ratio is at most $4\,2^{-d}$, giving at most $12\,4^{-s}$ per column. The log of the entire future correction is bounded by 4. The additional terminal probability in $W(P)$ is at least $1/3$. Telescoping in finite boxes and using this uniform geometric bound gives
$$
 W^*(P)\le9e^8 W(P),\qquad \sum_{P:\,l(P)=l}W(P)\le4^{-l}.
$$
All these paths have the same initial graph. A fixed length gives a prefix-free collection even when the endpoints differ.

Retain exact single-excursion factors and every $U_S$ of span at most three. Multiply the rest into the weight as
$$
 \exp\left(2\sum_{d(S)>3}y^{d(S)-3} U_S\right).
$$
At $y=1$ this is exact with the retained factors. Expand the exponential including all repeated occurrences and factorials. The sum of absolute monomials at $|y|\le2$ divided by the exact physical weight costs at most
$$
 \exp\!\left[12l(3/16)^3
 \left(\frac{1}{1-3/16}+\frac{2}{1-6/16}\right)\right]< e^{0.36 l}\qquad(l>0).
$$
The first summand accounts for removing the signed physical tail and the second for expanding with absolute values. With an extra marker $|v|\le2$ for each change of two-edge direction the bound is geometric since $2e^{0.36}/4<1$. The empty path causes no problem. This proves absolute convergence jointly over the path and interaction choices at the physical point. No maximum height or excursion width enters. It applies to forward paths with a flat incoming and outgoing slit. The separate spatial construction covers general slopes and both signs. It does not require approximating a sloping boundary by a floor.

## 4. A leading term at every order

Take $k\ge2$ adjacent copies of $(0,1,0)$ starting at $0,2,\ldots,2(k-1)$ and restore edge activity $z$. Each notch is $A_{2i,1}, B_{2i,1},A_{2i+1,1}$ for $0\le i<k$. Then
$$
 U_{[k]}(z)=(-1)^{k+1}z^{4k-6}+O(z^{4k-5}).
$$

Give edges distinct formal variables first. Each monomial of $\log Z$ has connected edge support since weights restricted to disconnected supports factor. In the subset difference, a monomial survives precisely if it touches all $k$ notches, with multiplier $(-1)^k$. To touch the first and last requires at least $D=4k-6$ edges by $\psi$. Equality forces the closest endpoints $A_{1,1}$ and $A_{2k-2,1}$, with $\psi$ increasing by one throughout. Each B-to-A step must go east. Each A-to-B step can stay on its row or drop, so equal endpoint heights force a horizontal path. It visits every intermediate notch. Degree $D$ leaves no repetitions or branches. For a simple chain of $D$ edges the square-free log coefficient is $(-1)^{D-1}$. For instance its independent edge subsets are color classes of the path conflict graph. The coefficient of $t$ in the number of proper $t$-colorings equals this log coefficient by $Z^t=\exp(t\log Z)$, and the coloring polynomial is $t(t-1)^{D-1}$. This gives the stated sign.

The coefficient proof stabilizes in finite boxes. Local probabilities are analytic near zero and real analytic for positive activity by the [matching measure on the path tree](https://arxiv.org/abs/1405.6740) with bounded support. Each finite deletion ratio is a product of such positive probabilities. Hence outside at most a countable set of positive activities all these orders are nonzero together. **This argument does not exclude $z=1$ from that exceptional set.** The physical calculation resolves orders two to six.

## 5. Numerical test and a scalar determinant obstruction

notches.py exposes the final notch conditional on any subset of the earlier ones. For a box of height $H$ it uses all A with their B neighbors on one side, and all B with their A neighbors on the other. In the former comparison an A probability is lower and a B probability is upper. The second comparison reverses them. This follows from the bipartite recursion by the first missing color. Common prior deletions preserve the comparison. Bound each new vertex separately so the mixed colors never require a monotonicity assumption on a joint probability. The mask transfer counts matchings exactly before division. All products and reciprocals round out on the $10^{-45}$ grid. 32 direct finite counts check both boundary implementations.

The output `full_ratio` bounds $\exp U_S$ by dividing the actual conditional by the prediction that includes every proper subset. The value `pair_ratio` uses only the single-excursion and pair terms containing the last excursion. Data in stage8, stage11 and high14 are integer endpoints in units of $10^{-45}$. The largest run uses 14 rows and padding 28. Opposite boundaries resolve all eleven geometries at height 11. The height-8 run left five consecutive excursions and the mixed staircase unresolved. The six-excursion prediction was made after the first five cases.

A stronger question is whether all subset probabilities could be scalar principal minors of one matrix. See [Lin and Sturmfels](https://arxiv.org/abs/0812.0601) for the general four-by-four problem and [Lyons](https://numdam.org/item/10.1007/s10240-003-0016-0.pdf) for determinantal measures. The following small elimination needs no classification theorem.

Take four consecutive probes and normalize $M_I=[N(I)/\prod_{i\in I}N(\{i\})]^p$, for $p=1$ and separately $p=2$. Singleton normalization is row scaling, so a representing matrix could be assumed to have diagonal ones. Measured $d_{ij}=1-M_{ij}>0$ force $K_{ij}K_{ji}=d_{ij}$. In each triple through index zero the oriented product $c=K_{0i}K_{ij}K_{j0}$ must solve
$$
 c^2-\big(M_{0ij}-1+d_{0i}+d_{0j}+d_{ij}\big)c+d_{0i}d_{0j}d_{ij}=0.
$$
All three discriminants have strictly positive lower bounds and both roots are positive. A Hermitian representation would require conjugate roots. Even for a general complex matrix, diagonal similarity can set $K_{0i}=1$ since no pair vanishes. Then $K_{i0}=d_{0i}$, $K_{ij}=c/d_{0j}$ and $K_{ji}=d_{ij}/K_{ij}$. This exhausts $2^3=8$ branches.

principal.py encloses square roots by integer square roots and evaluates determinants by signed permutations with rational intervals. A branch fails only when the last triple or the quartet is disjoint from its observed interval. Height 12 excluded six of eight for one copy. At height 14, width parameter 21, all eight fail for one copy and all eight for squared weights. Decisions precede decimal formatting. Consequently a scalar inclusion kernel with one index per excursion cannot represent these events, even with arbitrary singleton factors. This leaves block kernels, Pfaffians, transformations of the variables and cancellations in aggregated sums open.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
