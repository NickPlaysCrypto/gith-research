# Counting labelled ensembles with a fixed overlap histogram

Keep four named replicas and 15 named sites. Use eight ones per row. The first two columns have population one, the next nine have population two and the remaining four have population three. Choose three of the six row pairs to have Hamming distance ten. The other three have distance eight. Call distance ten **short** because taking the absolute spin overlap reverses this ordering for these two distances.

## Reconstruct the column counts

For a pair of rows $i,j$ let $r_{ij}$ be 3 on a short pair and 4 otherwise. These are the required intersections of their sets of ones, since $h_{ij}=16-2r_{ij}$.

1. Enumerate the 20 choices of three short edges.
2. For each choice, enumerate all nonnegative quadruples $d_i$ with sum four. Here $d_i$ counts population-three sites missing row $i$.
3. The number of population-two sites occupied by exactly $i,j$ must be $p_{ij}=r_{ij}-4+d_i+d_j$.
4. The number of sites occupied only by row $i$ must be $s_i=4+d_i-\sum_{j\ne i}p_{ij}$. Discard negative counts. Check that the pair counts sum to nine and the singleton counts to two.
5. The number of labelled arrays for this choice is

$$
\frac{2!\,9!\,4!}{\prod_i s_i!\prod_{i<j}p_{ij}!\prod_i d_i!}.
$$

Each accepted assignment has the desired row and column totals. Each array determines its own short edges and missing-row counts, so none is counted twice.

## Group by the mean triple score

Give each triple score two if it contains exactly two short edges and zero otherwise. This is the largest minus middle folded distance divided by the population standard deviation of the six distances. Average over all four triples.

| Short-edge graph | Mean | Labelled arrays |
| --- | ---: | ---: |
| Triangle and isolated vertex | 0 | 14,152,320 |
| Path | 1 | 63,141,120 |
| Star | 3/2 | 18,869,760 |

The total is 96,163,200. A second enumeration grouped column subsets separately by population and then matched row sums and intersections. Both methods gave every bin above. Under a uniform distribution on precisely these arrays the probability of score zero is 39/265. A different sampling mechanism can give different weights.

