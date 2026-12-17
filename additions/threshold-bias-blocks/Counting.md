# Counting the difference between two observation thresholds

The dependence on the channel budget reduces to a table of 60 integers. This derivation takes the invariant dimensions and the minimax rule as inputs. It concerns the unit round Poincaré quotient with the orientation in which the first negative frequency is −2.

## Inputs

Write a spin as $j=30q+t$ with $0≤t<30$. The dimension in degree $2j$ is $d(j)=q+1$ for $t$ in the set

```text
T = {0, 6, 10, 12, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28}
```

and $q$ otherwise. The negative and positive ranks are $(2j+3)d(j)$ and $\max(0,2j-1)d(j)$. For a budget of $m$ channels, let $a$ and $b$ be the first spins where the respective ranks strictly exceed $m$. The invisible energy thresholds at helicities $-1$ and $+1$ are $2a+2$ and $2b$. Their difference in positive-minus-negative order is $2(b-a)-2$.

## Why only the listed residues matter

At unlisted residues, the negative rank is at most $(60q+61)q$, smaller than the rank $(60q+3)(q+1)$ at the start of that spin block. For $q≥1$ the positive bound $(60q+57)q$ is likewise smaller than $(60q-1)(q+1)$. For $q=0$ both unlisted ranks are zero. Among listed residues each rank strictly increases, including across consecutive blocks.

Consider budgets in the half-open interval from $A=q(60q-1)$ to $(q+1)(60q+59)$. Its lower endpoint is the previous block's last negative rank when $q≥1$. All earlier positive ranks have also been exhausted. The upper endpoint is the current block's last negative rank.

For each listed residue the two ranks, after subtracting $A$, are

$$
61q+(2t+3)(q+1),\qquad 61q+(2t-1)(q+1).
$$

The positive expression at $q=t=0$ uses $-1$ in place of zero, which gives the same strict comparison for every allowed budget. If the positive block runs out, the next spin $30(q+1)$ has rank above the whole budget interval.

## A finite count for every block

Put $z=\lfloor (m-A-61q)/(q+1)\rfloor$. For $q≥1$, the first $60q-1$ budgets have $z<-1$. Both first spins are $30q$, giving difference $-2$. Every integer from $-1$ to $58$ then occurs exactly $q+1$ times. For $q=0$ only $0$ through $58$ occur.

This Python calculation counts the remaining intervals using the strict inequalities above.

```python
from collections import Counter

T = [0, 6, 10, 12, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28]

def difference(z):
    a = next(t for t in T if 2*t + 3 > z)
    b = next((t for t in T if 2*t - 1 > z), 30)
    return 2*(b-a) - 2

counts = Counter(difference(z) for z in range(-1, 59))
assert counts == {-2: 14, 0: 6, 2: 22, 4: 10, 6: 4, 10: 4}
assert difference(-1) == 10
assert sum(k*v for k, v in counts.items()) == 120
```

The first block therefore has sum $120-10=110$. Each later block has sum $120(q+1)-2(60q-1)=122$. Thus the sum through $n≥1$ complete blocks is $122n-12$. The mean tends to zero because these blocks contain $n(60n-1)$ budgets.

