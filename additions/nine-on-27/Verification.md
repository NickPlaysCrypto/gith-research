# Replay of the 27-site counterexample

For the conjectured threshold see [Leu](https://doi.org/10.1017/S1446181108000175). With one positive triple given, test four more disjoint triples. If j test positive, discard all the negatives. Order the surviving triples first, followed by the untouched sites. A mask uses bit zero for site zero.

| Surviving sites | Marks | Required triples | Inputs | Further tests |
| --- | --- | --- | --- | --- |
| 14 | 8 | 1 | 2,838 | 13 |
| 17 | 8 | 2 | 18,469 | 16 |
| 20 | 8 | 3 | 61,884 | 18 |
| 23 | 8 | 4 | 120,447 | 18 |
| 26 | 8 | 5 | 142,155 | 18 |

Use singletons on all but one site in the first two rows. For the last three, the policy tables contain one query per internal node. Split on intersection with that mask. Read the negative subtree first. A single remaining candidate supplies the guess without another test. A separate 20-site tree covers seven marks.

This yields 22 tests given the positive triple, 23 for eight marks on 26 ordinary sites, and 25 for nine marks on 27 sites by the pair reduction. These conclusions about upper bounds need only the first half of the verifier.

## Why the lower certificates work

Read each graph in order. Each row gives the site count, mark count, required positive masks, forbidden height, rule and edges. A row rules out a tree of that height. The final row supplies the target.

* Rule c counts candidates by inclusion and exclusion. A binary tree has at most two to the power of its height leaves.
* Rule s tests every pool with both branches small enough to fit. Within a consecutive run of sites with identical incidence, a permutation preserves the family, so only the number selected matters. For each remaining query an edge embeds an earlier impossible family into one answer. Its injection and fixed marks let any purported solver simulate that smaller problem with one fewer test.
* Rule p fixes a mark at x when every required mask containing x contains another site y. On inputs containing x, skip the first query that touches x or y. Simulate its positive branch, interchanging x and y throughout the remaining solver if only y was touched, then undo the interchange on output. The interchange preserves validity in this direction. Earlier answers are unaffected. A path that never touches either site must have both marked, since otherwise the swapped input would be indistinguishable. At a last query avoiding both, two different still possible inputs containing x would both have to contain y. Call these A and B. Replace x in A by a member of B outside A. Every initial positive requirement still holds because y stays. Earlier queries avoid both x and y, and earlier negative answers avoid all of B. This gives a third candidate before the last query, impossible for a single remaining bit. Thus the final query can be omitted if the path never touches the pair.

## Independent replay

Use Python 3.10 or later with assertions enabled. Save the code block beside the nine numerical appendices and run it there. The upper check reconstructs guesses from sets of candidates. The lower check is adapted from the project replay. The original Lean build and C++ search are separate.

~~~python
from pathlib import Path
from itertools import combinations
import json
def table(name):
    return Path(name+'.md').read_text().split('~~~')[1].split('\n',1)[1]

def replay(n,d,r,h):
    stream=iter(map(int,table(f'policy{n}_{h}').split()))
    def walk(family, height):
        assert family
        if len(family)==1:
            return 0
        assert height>0
        mask=next(stream)
        assert 0<mask<2**n
        left=walk([a for a in family if not a&mask],height-1)
        right=walk([a for a in family if a&mask],height-1)
        return 1+max(left,right)
    family=[sum(1<<j for j in s) for s in combinations(range(n),d)]
    family=[a for a in family if all(a & (7<<(3*i)) for i in range(r))]
    assert walk(family,h)==h and next(stream,None) is None
    print(n,d,r,len(family),h)
for args in [(20,7,3,16),(20,8,3,18),(23,8,4,18),(26,8,5,18)]:
    replay(*args)

import itertools
from math import comb
CASES = {
    "lb20.json": (20, 7, 3, 15),
    "lb23.json": (23, 8, 4, 17),
    "lb26.json": (26, 8, 1, 21),
    "un26h22.json": (26, 8, 0, 22),
    "un27h24.json": (27, 9, 0, 24),
}


def require(value, why):
    if not value:
        raise ValueError(why)


def volume(n, d, rows, avoid=0):
    terms = [(avoid, 1)]
    for p in rows:
        terms.extend([(x | p, -s) for x, s in terms])
    return sum(s * comb(n - x.bit_count(), d) for x, s in terms)


def feasible_cuts(n, d, rows, h):
    # Independently enumerate all multiplicities within contiguous equal-incidence runs.
    groups = []
    for sig, group in itertools.groupby(
        range(n), key=lambda i: tuple(p >> i & 1 for p in rows)
    ):
        sites = list(group)
        groups.append([((1 << a) - 1) << sites[0] for a in range(len(sites) + 1)])
    total = volume(n, d, rows)
    for x in itertools.product(*groups):
        q = sum(x)
        no = volume(n, d, rows, q)
        if max(no, total - no) <= 1 << (h - 1):
            yield q


def graph(g, target):
    n, d, r, h = target
    require(g[-1][:4] == [n, d, [7 << 3 * i for i in range(r)], h], "root")
    edges = 0
    for i, (n, d, rows, h, kind, links) in enumerate(g):
        require(
            0 < d <= n <= 27 and 0 <= h <= 24 and all(0 < p < 1 << n for p in rows),
            "state",
        )
        if kind == "c":
            require(not links and volume(n, d, rows) > 1 << h, "capacity")
            continue
        require(h > 0, "height")
        if kind == "s":
            require(
                [e[0] for e in links] == list(feasible_cuts(n, d, rows, h)),
                "missing cut",
            )
        else:
            require(kind == "p" and len(links) == 1, "rule")
        for q, v, j, f, mp in links:
            edges += 1
            require(0 <= j < i and 0 <= q < 1 << n and 0 <= f < 1 << n, "reference")
            n1, d1, L1, h1, *_ = g[j]
            require(h1 == h - 1 and d1 + f.bit_count() == d, "cost")
            require(
                len(mp) == len(set(mp)) == n1
                and all(0 <= a < n and not (f >> a & 1) for a in mp),
                "injection",
            )

            def pull(p):
                return sum(((p >> a) & 1) << u for u, a in enumerate(mp))

            def hit(p):
                b = pull(p)
                return bool(f & p) or any(b & x == x for x in L1)

            require(all(hit(p) for p in rows), "row implication")
            if kind == "p":
                require(
                    q.bit_count() == v.bit_count() == 1
                    and 0 < v < 1 << n
                    and v != q
                    and f & q,
                    "pivot",
                )
                require(all(not p & q or p & v for p in rows), "reserve")
            else:
                require(type(v) == bool, "answer")
                require(hit(q) if v else not (f & q or pull(q)), "answer")
    return len(g), edges



for name, target in CASES.items():
    print(name,graph(json.loads(table(name[:-5])),target))
~~~
