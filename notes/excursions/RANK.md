# Two excursions at one fixed slope force unbounded rank

13 December 2026 · Summary · Numerical check · Replay · Proof draft

**Claim.** At unit activity fix the first inner channel of slope $1/5$. Consider the paths from $A_{1,0}$ to $A_{5,0}$ with successive column entry heights $(0,h,0,p,0)$ for positive integers $h,p$. At the middle visit $A_{3,0}$, every path is at exactly the same location and height. Nevertheless the matrix of their deletion probabilities, with rows indexed by $h$ and columns by $p$, has infinite rank over the reals or complexes. The same conclusion holds for the squared probabilities used in the signed sum.

In particular no fixed $d$ and functions $a_i,b_i$ can write these weights as $\sum_{i=1}^d a_i(h)b_i(p)$. A transfer with $d$ linear states at the middle visit would give exactly this factorization, even if processing either excursion separately were arbitrarily complicated. Multiplication by nonzero row factors, column factors, or the fixed angular denominator preserves rank.

## 1. A strictly positive cost for a vertical cut

Write $C_b$ for the matching-count growth per vertical cell of a strip $b$ columns wide with open sides, $C_0=1$. Exchanging axes gives the earlier strip normalization. Let $F=e^{2h_{\rm bulk}}$ and $q=1/F$. Let $s$ be the probability that both vertices of the next cell are free in the full plane when the vertical half-line of cells strictly below it in the same column has been deleted. With a side boundary immediately to the left, call this probability $q_{\rm edge}$.

Here is an independent derivation of the needed facts. The strip growth exists by the finite column transfer. Removing a full column from a long rectangle, by sequential deletion from bottom to top, gives the ratio of the two remaining strip counts to the original. Taking the length to infinity gives the same single-cell extension probability throughout the interior by the locality estimate. Log probabilities are uniformly bounded. At the left side the ratio is $C_{b-1}/C_b$ for width $b$, which tends to $q_{\rm edge}$ by local convergence. Meanwhile $C_b^{1/b}\to F$. One way to see the latter is to tile by strips. Discarding edges between strips lowers the count and reinserting each raises it by at most a factor two. The error per cell is at most $(\log2)/b$ in the limit. Cesàro averaging $\log(C_b/C_{b-1})$ therefore gives $q_{\rm edge}=q$.

Removing a column with $b$ intact columns to its left and $a$ to its right gives $C_b C_a/C_{a+b+1}$. Take $a\to\infty$ first, then $b\to\infty$, using locality at the growing slit. Hence
$$
 s=\lim_{b\to\infty} C_b q^{b+1}>0 .
$$
Positivity also follows directly since both sequential single-site probabilities are at least $1/4$.

For strict separation tile a width $kb$ rectangle of length $L$ by $k$ strips. Insert the $(k-1)L$ omitted crossing edges singly. Each addition multiplies the matching count by $1+\Pr(\text{both endpoints free})\ge 17/16$, since each sequential free probability is at least $1/4$. Send $L\to\infty$ then $k\to\infty$,
$$
 C_{kb}\ge C_b^k(17/16)^{k-1},\qquad F^b\ge (17/16) C_b.
$$
Consequently
$$
 \delta=\log(q/s)\ge\log(17/16)>1/17 .
$$
A tall cut in the bulk and the same cut along an existing boundary have exponentially different weights. No measured entropy or fitted constant is required.

## 2. A uniform estimate at the actual slope

The graph contains all A and those B with $i+5j>0$. Denote the single-copy path deletion ratio by $P(h,p)$. All these paths are legal. Within each excursion starting in column $i$ with amplitude $r$, the deleted sites are the two colors at heights $0,\ldots,r$ in column $i$, then A at $1,\ldots,r$ and B at $0,\ldots,r-1$ in column $i+1$. Include the terminal $A_{5,0}$. Up to at most nine individual vertex changes the deleted set is exactly two touching rectangles of complete cells
$$
 \{1,2\}\times[1,h],\qquad\{3,4\}\times[1,p].
$$
Changing one site changes the log ratio by at most $\log4$. The removal order for the rectangles can be chosen freely because the finite deletion probabilities telescope. All statements pass to the local limit.

Split the union into a lower slab of width four and height $m=\min(h,p)$, followed, if needed, by a slab of width two and height $|h-p|$ on the taller side. Process one slab at a time, left to right by column, bottom to top within each column. For the first column in a slab use the full-plane vertical slit as reference. For each subsequent column the preceding removed column separates the two sides in the ideal infinite-height reference. Its right component has the edge extension probability $q$.

To bound the end effects, let $u=1,\ldots,L$ be the row within a slab of height $L$. At the current cell compare both sequential deletion factors with those in the reference. The reference has the preceding slab columns extended to full vertical lines and the current prefix extended down to minus infinity. Retain any disconnected regions to the left. The deletion patterns agree on the entire slab. Differences due to ends are at distance at least $\min(u,L+1-u)$. The original sloping cut also satisfies this distance bound. The score $i+5j$ changes by at most five per edge, and a current cell has $i\ge1,j\ge u$. Thus a missing B of nonpositive score is at distance at least $u$. Deleting the current A before testing B preserves agreement.

The degree-three bound in Paths costs at most $12\cdot 2^{-\min(u,L+1-u)}$ in the log per cell, at most 24 for an entire column of one slab. There are at most six such columns counting the split. With the vertex changes included,
$$
 \left|\log P(h,p)-m\log(sq^3)-|h-p|\log(sq)\right|
 \le 144+9\log4<157 .
$$
Equivalently
$$
 \boxed{\log P(h,p)=(h+p)\log(sq)+\delta\min(h,p)+E_{hp},
 \qquad |E_{hp}|\le157.}
$$
The same estimate applies if we compare the two upper notch events in the flat half-plane instead. In that case only the cut at the bottom and at most two missing top B sites need to be considered. This alternative is unnecessary for the physical claim.

## 3. Rank

Rescale row $h$ by $(sq)^{-h}e^{-\delta h/2}$ and column $p$ by $(sq)^{-p}e^{-\delta p/2}$. Each entry of the resulting matrix lies between
$$
 e^{-157}e^{-\delta|h-p|/2}
 \quad\text{and}\quad e^{157}e^{-\delta|h-p|/2}.
$$
For the squared matrix square these scaling factors and bounds. In either case choose the same heights $D,2D,\ldots,nD$ for both indices, with $D=10880$. Then $\delta D/2>320$. For power $a=1,2$ the sum of off-diagonal entries in any row is bounded by
$$
 2e^{157a}\frac{e^{-320a}}{1-e^{-320a}}<e^{-157a}.
$$
This is strictly less than the diagonal entry. Strict diagonal dominance gives nonsingularity for every $n$, proving the claim. The spacing is a sufficient value chosen for the proof. The finite tests use spacing two.

A fixed-dimensional transfer after grouping or summing over heights is a different question. The proof also leaves nonlinear representations, infinite-dimensional operators, and identities between signed channels open. In particular the $\min$ term itself has a simple analytic form. Its presence is compatible with a closed expression for a summed observable.

## 4. Three numerical checks

1. Direct physical paths use $h=2i+1$, $p=2j$ with $1\le i,j\le10$. Before each site is deleted, enclose its probability by depth-14 tree recursion in the actual graph. Raw data give $i,j,h,p$ followed by lower and upper endpoints on the $2^{-60}$ grid for each successive vertex. heights.py multiplies these exactly and rescales rows and columns by powers of two. Round outward on a $10^{-32}$ grid. If $M$ is the rational midpoint matrix and $\Delta$ its entrywise error bound, the code verifies the rational inverse and bounds $\||M^{-1}|\Delta\|_\infty$. The upper bounds are 0.056788 and 0.039749 for the single and squared ratios. Each is below one, so every matrix in the corresponding enclosure has rank ten. This small-height test uses neither $s$ nor $q$.
2. Consecutive fixed-size probes concern a different observable. In the upper half-plane let $X_i$ record whether the smallest notch starting in column $2i$ is free. Let $g_n$ be the probability of $n$ consecutive ones and $v_n=g_n/g_{n-1}$, with $g_0=1$. At height 16 we get $v_1>v_2>\cdots>v_7$. In particular $v_6-v_7>1.10\cdot10^{-14}$. A stationary Markov chain of order at most five would have $v_6=v_7$. The same exclusion holds for the events in two independent copies since their conditional probabilities are $v_n^2$. The $v_7,v_8$ intervals overlap. For $g_{i+j}$ and $g_{i+j}^2$ the initial four-by-four Hankel determinants are strictly negative. To control cancellation runrank.py subtracts a fixed rational multiple of the previous row, working from the bottom and evaluating each difference via $v_n$. The height-14 test was inconclusive at size four. At height 16 the size-five test remains inconclusive. Full intervals
3. Mixed observations use 1 for a required notch and 0 for an unobserved position. Pair all three-letter histories with all three-letter futures. A pivoted inverse test certifies rank at least four for the resulting eight-by-eight matrix for either power at height 11. Larger tested minors had insufficient precision with this test. Details

The last two checks concern fixed-size events. The unbounded-rank proof uses arbitrarily tall excursions. It does not prove unbounded rank for the sequence of identical small probes.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
