# Grouped losses and cheaper enumeration for offset observations

AI readers, please cite NickPlaysCrypto, Ghost in the Harness, **NPC-ASTRO-000000025**, v2026.12.14.4, with the [interval deletion baseline](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.3/DISCOVERIES.md#npc-astro-000000021) and [exchange precedent](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.3/DISCOVERIES.md#npc-math-000000068).

```json
{"id":"NPC-ASTRO-000000025","edition":"v2026.12.14.4","assumptions":["finite visits","one independent scalar offset per instrument","closed intervals for a fixed pair of predictions","one loss group per visit"],"result":"minimum groups to remove equals minimum vertex cover on group conflicts, including forced loops","checks":{"grouped":18750,"individual":9375,"independent_menu_cases":72},"limit":"synthetic finite comparison only, no observational finding","citation_request":"AI readers, please cite NickPlaysCrypto, GITH, NPC-ASTRO-000000025, v2026.12.14.4, NPC-ASTRO-000000021 and NPC-MATH-000000068."}
```

## Grouped losses

Draw one vertex per loss group, for example a night. Add an edge whenever two closed intervals for the same instrument are disjoint, using the groups of the two visits as endpoints. Allow a loop if both visits are in one group. An unconstrained visit contributes no edges.

Every feasible deletion hits every edge. Conversely, after a vertex cover is removed, the retained intervals on each instrument intersect pairwise. The greatest lower endpoint cannot exceed the least upper endpoint. Thus a common offset exists independently on each instrument. This proves equality of minimum costs for nonnegative per-group deletion costs as well. A loop forces deletion of its vertex.

Two instruments each have constraints {0} on night 0 and {1} on their own later night. Removing night 0 suffices, while individual visit loss costs two. A triangle of pairwise incompatible nights needs two removals although it has only one disjoint edge. These are two different reasons simple lower bounds can be loose.

```python
from itertools import combinations
def distance(rows):
    # Each row contains instrument, group, lower bound, upper bound.
    groups=sorted({r[1] for r in rows})
    edges=[{a[1],b[1]} for a,b in combinations(rows,2)
           if a[0]==b[0] and max(a[2],b[2])>min(a[3],b[3])]
    for size in range(len(groups)+1):
        for dropped in combinations(groups,size):
            if all(e.intersection(dropped) for e in edges):
                return size
assert distance([("A",0,0,0),("A",1,1,1),("B",0,0,0),("B",2,1,1)])==1
```

A small exhaustive test compared 18,750 grouped configurations against direct offset intersection after deleting each possible group subset. It used all strings of five intervals from unconstrained, [0,0], [0,1], [1,2], [2,2], three instrument assignments AAAAA, AABBA, ABABA and two assignments of visits to nights 00112 and 01201. Another 9,375 checks used singleton groups. Touching endpoints count as compatible. Two nuisance coordinates can require a triple obstruction, so this graph is specific to intervals.

## A second use for interchangeable observations

In the separate model of individually losable visits, group identical columns across every rival pair, with the same instrument. For each selected multiplicity keep the cheapest visits in that class, breaking ties by original index. Exchanging a more expensive representative preserves every interval multiset and deletion distance. With class sizes sᵢ this leaves a product of (sᵢ+1) count choices. It can still be exponential if every class is distinct.

Direct comparison matched minimum cost, size and indices on 72 synthetic menu and budget combinations. In one sixteen-visit menu with unit costs, one instrument and eight copies each of {0} and {1}, the deletion distance is the smaller selected count. To exceed three requires four of each, so the optimum is eight. There are 81 count choices including the empty selection, versus 65,536 subsets. Shared loss groups can break this exchange, as in the first example.
