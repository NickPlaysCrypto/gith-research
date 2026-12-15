# An edge-by-edge cancellation test

For real symmetric hopping K and a diagonal matrix D of signs, the (i,j) entry of KD + DKᵀ equals Kᵢⱼ(Dᵢᵢ + Dⱼⱼ). Opposite signs cancel. Equal signs double the hopping magnitude. For a zero-diagonal matrix, some choice of signs cancels all entries exactly when the graph of nonzero edges is bipartite. This is the usual two-coloring condition. EdgeControl.lean checks the scalar factorization and the equal-sign case.

The example uses four periodic cells, each with a hub and two rim sites. Connect each hub to the two rims in its cell and the corresponding rims one cell back along each axis. Assign opposite signs to the hub and rim sites. Add the diagonal term −2μD separately. At μ = 0 every term cancels. Changing μ to 1/4 leaves diagonal residuals of magnitude 1/2. A unit bond between the two rims in one cell at μ = 0 produces two off-diagonal entries of magnitude 2.

## Reproduce the example

This exact Python 3 calculation computes the two matrix products by summation. The three tests use the same vertex ordering.

```python
from fractions import Fraction as Q
from itertools import product

indices = range(12)
def site(x, y, kind):
    return 3 * (2 * (x % 2) + y % 2) + kind

K = [[0] * 12 for _ in indices]
D = [[int(i == j) * (1 if i % 3 == 0 else -1) for j in indices]
     for i in indices]
for x, y in product(range(2), repeat=2):
    hub = site(x, y, 0)
    for rim in (site(x, y, 1), site(x-1, y, 1), site(x, y, 2), site(x, y-1, 2)):
        K[hub][rim] = K[rim][hub] = -1

def probe(mu):
    values = []
    for i, j in product(indices, repeat=2):
        x = sum(K[i][k] * D[k][j] + D[i][k] * K[j][k] for k in indices)
        values.append(abs(x - 2 * mu * D[i][j]))
    return max(values), sum(v != 0 for v in values)

assert probe(0) == (0, 0)
assert probe(Q(1, 4)) == (Q(1, 2), 12)
K[1][2] = K[2][1] = -1
assert probe(0) == (2, 2)
```

The setting was prompted by [Kim and Kim on the Lieb lattice](https://arxiv.org/abs/2612.21652v1). See also [Arovas et al. on Hubbard-model symmetries](https://arxiv.org/abs/2103.12097). The calculation tests one matrix expression under the stated convention. It does not replicate Monte Carlo data or determine a transition temperature.
