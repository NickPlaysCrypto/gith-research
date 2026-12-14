# Six fresh triples anywhere force 23 tests

**Hu–Hwang–Wang group testing · 13 December 2026 · local Lean result**

Eight sites out of 26 are marked. One given triple B is known to contain at least one mark. Each paid query asks whether a chosen pool meets the marked set. The strategy must determine the whole marked set.

**If every valid input encounters at least six fresh triples anywhere along its run, the optimal worst-case height is exactly 23.** A fresh triple is a paid query of exactly three sites, all outside B and absent from every earlier query on that run. A singleton, pair, crossing pool or any other test consumes its sites for this purpose. The six triples may be chosen adaptively. Other queries can come before, between and after them.

Consequently, any solving tree of height at most 22 must have an **actual valid input** on which it asks at most five fresh triples in total. That condition is necessary. It does not establish that a shorter tree exists. The unrestricted cutoff and the prior 262/97 result are unchanged.

Main Lean theorems · Rearrangement proof · Verification · Independent counts

## What changed

The [previous proof](../sparse/README.md) used seven fresh tests at the start. Two separate arguments remove restrictions.

1. **The seventh test can be anything.** Even one path of six fresh triples with one or two negative answers forces height 23. There are 6 + 15 = 21 such answer words. All other paths are unconstrained. This follows from the exact costs below.
2. **Fresh tests need no fixed positions.** If every valid input path has at least k fresh triples, the strategy can be transformed into one whose first k tests are fresh triples without increasing height. This general theorem uses symmetry of unused labels. Applied with k = 6 it gives the main result. The rearrangement requires the quota on all valid inputs.

| Negative answers in six | Live sites | Known positive triples including B | Candidates | Exact remaining tests |
|---:|---:|---:|---:|---:|
| 2 | 20 | 5 | 32,805 | 17 |
| 1 | 23 | 6 | 41,553 | 17 |

In both rows, a height-22 tree has only 16 tests left. Each candidate count fits into 16 bits. The obstruction comes from which partitions a pool can realize. The upper bound tests a seventh fresh triple and uses the earlier verified continuation. Another result, **six positive triples on 19 live sites require 16 tests**, survives deletion of one free site from the earlier 20-site case. The matching upper theorem for 19 sites assumes an ambient set of at least 20, as holds here.

## How the arbitrary question is handled

For the next query let c count tested sites in the disjoint positive triples, and f count tested sites elsewhere in the live set. The following rule selects a child that cannot finish in the budget. The other child may also be too hard.

| Live sites and triples | Choose negative when | Choose positive otherwise | Pools mapped to negative / positive |
|---|---|---|---:|
| 20 and 5 | c = 0 and f ≤ 2, or c = 1 and f ≤ 1 | All others | 106 / 1,048,470 |
| 23 and 6 | c = 0 and f ≤ 3, or c = 1 and f ≤ 1 | All others | 134 / 8,388,474 |
| 19 and 6 | c ≤ 1 | c ≥ 2 | 38 / 524,250 |

For example, on 20 sites a query with one site inside a known triple and one outside has a hard negative answer. Adding a second outside site gives a hard positive answer. A query of two sites from different positive triples already has a hard positive answer. The proof covers every choice of labels.

A positive witness for a smaller query works for every larger query. A negative witness for a larger query works for every smaller one. Cover.lean checks the two endpoints of a range of queries and subdivides only when necessary. Each witness includes a verified embedding of a hard subfamily. Geometry.lean also allows overlapping or repeated positive rows when each contains the live part of at least one of a packing of disjoint triples. Some crossings destroy the packing and require the more detailed child proof.

## Why the rearrangement works

The untouched sites are interchangeable. After any earlier test Q, permutations among sites still unused preserve the candidate family on each branch. Suppose both children begin with fresh triples, possibly different ones. Exchange unused labels within one child until their first triples agree. The common triple can now be asked before Q. Repeating this operation postpones Q past any common number of fresh tests. The answers still choose the correct continuation, and two tests still cost two levels.

normalize inducts on the tree. A branch reached by no valid input can borrow a tree from its sibling to complete the rearrangement without increasing height. This step is why the quota is only required on real inputs. The proof is independent of the particular number of marks. Outcome.lean uses the six-test obstruction, and the earlier attaining strategy supplies the opposite inequality.

## Five tests leave only two kinds of pairs

Suppose the first five paid questions on a path are fresh triples, with four positive answers and one negative in any order. There are **74,358** possible marked sets, five disjoint positive triples including B, and eight untouched sites. The three sites in the negative triple are dead. A height-22 tree has 17 paid tests left.

The next-pair theorem proves that the next pool, restricted to the 23 live sites, must contain **exactly two sites**. At least one belongs to a known positive triple. They cannot both be in the same triple. This holds for arbitrary labels, arbitrary later queries, and any additional dead sites in the pool.

| Possible pair | Number of labelled pairs | Negative candidates | Positive candidates |
|---|---:|---:|---:|
| One site from a positive triple and one untouched site | 120 | 33,453 | 40,905 |
| One site from each of two different positive triples | 90 | 25,245 | 49,113 |

These are necessary conditions. The [follow-up](../five/README.md) now excludes both pairs. The two types have different answer counts, so symmetry alone cannot identify them.

**How the reduction works.** A pool with no covered site can be defeated using the 20-site or 23-site obstruction. A pool containing three free sites also has a hard positive answer. For the other pools the independent count leaves 7,050 labelled pools in 12 symmetry classes after the simple population bound. Five additional hard answers reduce this to 210 pairs.

| Representative | Hard answer | Candidates on that side |
|---|---|---:|
| Two sites in the same triple | Positive | 55,350 |
| One covered site alone | Negative | 43,470 |
| Two different triples, one site each, plus a free site | Positive | 55,188 |
| Three different triples, one site each | Positive | 59,805 |
| One covered site plus two free sites | Positive | 49,221 |

The Lean filter uses all five answers and both earlier obstructions directly. It verifies a binary partition of the entire query space. Each closed leaf rules out an interval by a verified embedding. Each permitted leaf is a single labelled pair. The proof does not depend on trusting the population counts.

## Follow-up on 14 December 2026

The [five-triple proof](../five/README.md) now rules out both types. A mixed pair fails on a negative answer and a pair from different triples fails on a positive answer. This lowers the quota from six to five. The table above records the candidates at the earlier stage of the argument.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
