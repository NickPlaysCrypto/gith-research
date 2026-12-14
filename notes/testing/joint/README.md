# When a scan of disjoint triples costs exactly 3d−1 tests

**Hu–Hwang–Wang group testing · 13 December 2026 · local result**

On 3d+2 sites, exactly d are marked. One specified triple B is known to contain at least one mark. A test reports whether a pool intersects the marked set. Suppose the first d−1 paid tests scan further disjoint triples, all disjoint from B. The continuation can use arbitrary adaptive pools.

**For 2 ≤ d ≤ 8 the optimal worst-case cost in this class is 3d−1 paid tests.** Lean verifies the lower bound through d = 7. The d = 8 lower bound and the explicit upper strategies use independent finite replay. The unrestricted cutoff and the earlier 262/97 result are unchanged. The result puts no constraint on a strategy that departs from the prescribed scan early enough.

[Lean prefix theorem](../../../formal/testing-joint/Prefix.lean) · Numerical results · Independent checker · Verification record

## Which branch forces the cost?

After the scan let r be the number of positive triples including B. Removing the negative triples leaves 3r+2 sites. Relabelling gives r positive triples and two other sites. The remaining budget in a putative tree of height 3d−2 is 2d−1. The number of candidates is the coefficient of x^d in (1+x)² (3x+3x²+x³)^r.

| d | r used for the lower bound | Candidates | Tests left in a short tree | Exact residual cost | Exact paid total |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 9 | 3 | 4 | 5 |
| 3 | 2 | 36 | 5 | 6 | 8 |
| 4 | 3 | 135 | 7 | 8 | 11 |
| 5 | 4 | 486 | 9 | 10 | 14 |
| 6 | 5 | 1,701 | 11 | 12 | 17 |
| 7 | 6 | 5,832 | 13 | 14 | 20 |
| 8 | 6 | 21,870 | 15 | 16 | 23 |

For the lower bound, prescribe one negative answer at d ≤ 7 and two at d = 8, with all the other triples positive. Every row of the table has a nonempty family. [scan_height](../../../formal/testing-joint/Prefix.lean) only needs the specified sequence on the first-negative, then all-positive path. It leaves the other branches unconstrained. [scan_obstruction](../../../formal/testing-joint/Scan.lean) handles the residual geometry, regardless of the order in which the pools were queried.

For the upper bound, if r = d, test at most two sites of each triple. Each contains exactly one mark and both free sites are unmarked. If 3r+1 ≤ 2d, test all but one live site individually and infer the last from the known total. For every remaining feasible (d,r), the policy file supplies a decision tree of height at most 2d. results.py checks coverage of all these cases and tests each stored policy against every candidate. Thus the same fixed scan attains (d−1)+2d.

**A change at eight.** Seven positive triples and two free sites with eight marks have 19,683 possibilities. The stored 15-test tree matches the counting bound. A proof following only the one-negative outcome therefore fails here. Six positive triples with two extra marks force 16 tests. The number of surplus marks is a useful variable to track alongside the number of positive rows.

**A one-site threshold at seven.** With six positive triples and one free site, 5,103 inputs require exactly 13 tests. Deleting that site leaves 4,374 possibilities, still more than 4,096, so the optimum remains 13 by restriction. Adding a second free site raises it to 14 even though the 5,832 candidates still fit under 8,192.

## The joint bound and how the certificate uses it

A demand a for a family means that every solving tree of height h satisfies a ≤ 2^h. For an informative pool Q, let L and R be its negative and positive families and let a and b bound them, each at least its own population. The demand at this split is

> J = |F| + (a−|L|) + (b−|R|) + |a−b| = 2 max(a,b).

This identity separates the original population, the two internal costs and the final imbalance. Only the excesses are added to |F|. The two children share a height limit and the same Q. Minimize over Q for the parent lower bound. The maximum operation already appeared in [Cert.query](../../../formal/testing-hhw-global-invariant/Tree.lean). The useful additions are the saved tests within children, explicitly bounded split depth and reuse of two endpoint witnesses throughout an interval of queries.

[Joint.lean](../../../formal/testing-joint/Joint.lean) proves the identity and soundness of the numeric rules. The fibre rule admits the existing incidence-rank estimates. A transfer saving q tests multiplies a residual demand by 2^q if that demand exceeds one. This last guard matters when height subtraction saturates at zero. The pivot rule uses the earlier exchange argument. If every positive row containing x also contains y, conditioning on x marked and deleting it can save one test, even when y occurs in additional rows. See `dominate_one`. The 23 pivot moves in the seven-mark graph all come from interchangeable sites in a required pair. At eight, 85 of 560 moves use asymmetric incidence.

For a height refutation it suffices to exhibit **one** over-budget child for every Q. The other can keep its population bound. The finite checker uses this decision version. Its Lean proof works directly with positive histories and cell profiles. It does not depend on a Python evaluation of J.

### Why both branches can be handled with few shapes

For I ⊆ Q ⊆ K the positive family of I embeds in the positive family of Q. The negative family of K embeds in the negative family of Q. [interval_load](../../../formal/testing-joint/Joint.lean) proves the two inclusions at the level of lower certificates. Thus a hard positive pool rules out all its supersets, and a hard negative pool rules out all its subsets. The two covers need only meet everywhere. They can overlap.

This is the same enumeration problem that arises in finding minimal paths and cuts in [network reliability](https://www.sciencedirect.com/science/article/pii/S0166218X06002162) and in [monotone Boolean dualization](https://epubs.siam.org/doi/10.1137/080734881). The transferable step is to enumerate boundary sets, then verify that the two closures cover the cube. The cost of a boundary witness still needs its own proof.

Write c for the number of queried sites inside the six triples and f for the number of queried free sites. frontier.py checks the following sufficient choices of a hard child against all 1,048,576 pools at each root. These are choices of witnesses. They need not classify the exact difficulty of the unselected child.

| Marks | Use the positive child when | Use the negative child otherwise | Positive / negative pools |
|---:|---|---|---:|
| 7 | c ≥ 2 | c ≤ 1 | 1,048,500 / 76 |
| 8 | c ≥ 1 and c+f ≥ 2 | c = 0 or c+f ≤ 1 | 1,048,554 / 22 |

For seven marks, two sites from one triple already give 4,131 positives, over the 4,096 allowance. Two from different triples give only 3,564. For c ≤ 1, enlarge Q to one triple site and both free sites. The negative child has only 2,673 inputs. These last two cases are the nontrivial root dependencies `bad51` and `bad23` in [Seven.lean](../../../formal/testing-joint/Seven.lean). The negative child leaves a required pair. Conditioning on one member consumes a test and reduces to five triples, one free site and six marks. That smaller state itself needs 12 tests.

At eight the maximal negative questions are the free pair and a singleton from a triple. The minimal positive questions are a pair from one triple, a pair across triples, or one triple site together with one free site. All five shapes fit the raw 16,384-leaf child budget. Even the same-triple positive child, with **16,362** candidates, needs a structural argument.

## What counting missed

The previous eight-level control puts every seven-mark candidate into a group of at most 32. control.py computes each group's optimal continuation. It builds every possible answer partition by taking unions of single-site columns, discarding a partial union only when its positive side already exceeds the child capacity.

| Depth reached | Optimal further tests | Groups | Inputs |
|---:|---:|---:|---:|
| 7 | 5 | 7 | 186 |
| 7 | 6 | 4 | 108 |
| 8 | 4 | 1 | 16 |
| 8 | 5 | 192 | 4,406 |
| 8 | 6 | 41 | 1,116 |

Exactly 41 of 245 groups exceed the real remaining budget. The early stops at depth seven have room for six tests. This calculation diagnoses one fixed prefix. The lower certificate covers all adaptive continuations, including ones that choose a different first question.

## Next experiment

For d = 9, start by finding **which** surplus count could obstruct height 17. Test the seven-triple, two-surplus state and the six-triple, three-surplus state separately. Try constructing a policy before launching a lower-bound search. Enumerate minimal positive and maximal negative boundary shapes under row permutations. Any uncovered pool is a concrete candidate for a cheap split. A useful general theorem would have to transport a cover through a crossing question that changes the row intersections. The two small threshold formulas above supply test cases, with no asserted extrapolation.

## Replay

Keep this folder beside `hhw-global-invariant`, `stopping` and `escape`. In this folder use Python 3.10 or newer.


The first command checks stored evidence and reproduces the Lean script. The second also repeats the searches byte-for-byte and builds the entire Lean dependency chain in a clean directory. The formal replay needs the [prior toolchain and verifier](../stopping/README.md#6-reproduction-and-context). The verification record gives the precise scope and limits.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
