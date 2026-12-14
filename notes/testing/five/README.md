# Five fresh triples anywhere force 23 tests

**Hu–Hwang–Wang group testing · 14 December 2026 · verified locally in Lean**

There are eight marked sites among 26. One triple B is given positive for free. A paid test asks whether any marked site belongs to the pool. The objective is to recover the entire marked set.

**Both remaining pair types are ruled out.** If every valid input encounters at least five fresh triples anywhere on its run, the exact worst-case cost is 23 paid tests. A fresh triple consists of three sites outside B and outside every earlier test on that run. Other tests are unrestricted and consume their sites for freshness.

Consequently, any strategy solving this problem in 22 tests must have a **real input with at most four fresh triples in total**. The unrestricted cutoff remains open. No public submission was made.

Main theorems · History bound · Four-triple restriction · Verification and replay

## How the last two pairs fail

Follow five initial fresh tests with one negative and four positives in any order. This leaves 23 live sites, five positive triples including B, eight other live sites and 74,358 possible inputs. A tree of height 22 has 17 levels left. The earlier proof required its next live pool to be one of 210 pairs. Each type now has an answer that cannot finish in the remaining 16 levels.

| Pair | Labelled choices | Hard answer | Candidates after that answer |
|---|---:|---|---:|
| One site from a known triple and one unused site | 120 | Negative | 33,453 |
| One site from each of two different known triples | 90 | Positive | 49,113 |

Both counts fit in 16 bits. The impossibility comes from the restricted partitions a pool can realize. The proof also checks the whole query space directly, so it can stand without the earlier pair classification.

For the **mixed pair**, a negative answer leaves 21 sites, four positive triples and a positive pair. The two sites of that pair are interchangeable. Charge one test and remove one marked site by [dominance](../../../formal/testing-joint/Joint.lean). A short strategy would then give a 15-test solution for seven marks on 20 sites with four triples. Lean proves the exact cost there is 16. The same reduction at seven marks leads to six marks on 17 sites.

For the **crossing pair**, a positive answer couples two triples. In the labelling used by crossing_positive, the extra positive pair is {0,1}. The triples are {0,11,12}, {1,13,14}, {2,3,4}, {5,6,7} and {8,9,10}. Every next query is checked. One useful reduction is to test a non-endpoint of the first triple with an unused site. A negative answer shrinks the first triple to a pair that shares an endpoint with the crossing pair. The checker can then apply dominance even when the two sites have different incidence patterns.

## One rule for all pools

Let c be the number of tested sites among the disjoint positive triples and f the number elsewhere among live sites. With eight or seven marks, choose the negative answer when **c = 0 and f ≤ 2**, or **c = 1 and f ≤ 1**. Choose positive in every other case. With six marks the second threshold drops to f = 0. These rules select a hard side, without asserting that the other side is easy.

A smaller pool's positive answer extends to larger pools. A larger pool's negative answer extends to smaller pools. At the eight-mark root, 729 endpoint witnesses cover 8,388,608 labelled pools. Of these, 172 are assigned negative and 8,388,436 positive. The independent replay checks the coverage and both pair counts.

## Exact costs for three sizes

For d marks on 3d+2 sites with a given positive triple, the following results hold.

| Marks | Starting sites | Fresh triples required per valid run | Exact paid cost | Live sites after one negative | Positive triples | Remaining candidates | Exact remaining cost |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 20 | 3 | 17 | 17 | 3 | 4,725 | 14 |
| 7 | 23 | 4 | 20 | 20 | 4 | 19,008 | 16 |
| 8 | 26 | 5 | 23 | 23 | 5 | 74,358 | 18 |

The remaining costs are unrestricted. The matching upper bound asks two more disjoint triples and uses the earlier endgame. Even a **single initial path** of d−3 fresh tests with one negative suffices for the lower bound. For scattered tests the quota is required on every valid input. Transfer.lean applies the earlier reordering lemma to convert that quota to an initial scan without increasing height.

## Histories beyond disjoint scans

The eight_history theorem also applies after arbitrary overlapping tests. Let V be the live sites after all negative answers and include B among the positive rows. Select a set P of a live sites and a live reserve site y outside P. Every positive row meeting P must contain at least two sites from P ∪ {y}. Remove P and the rows meeting P. Among the remaining live sites, find disjoint triples such that each remaining row contains at least one whole triple. Rows may share the same witness.

The following thresholds suffice to force at least 23 tests. The selected marks are charged by the [reserve lemma](../../../formal/testing-stopping/Reserve.lean).

| a | Tests already paid, at least | Live sites before removing P, at least | Disjoint triples required |
|---:|---:|---:|---:|
| 0 | 5 | 23 | 5 |
| 1 | 6 | 21 | 4 |
| 2 | 7 | 19 | 3 |

## Four fresh triples

The opening theorem gives a further necessary condition. Assume every valid run has at least four fresh triples and the tree has height at most 22. The first query must be either a fresh triple or a pool taking one or two sites from B and zero, one or two sites outside B. These seven shapes give 1,771 + 6 × 277 = 3,433 labelled pools.

For a nonfresh opener containing three outside sites, force a positive answer on a triple inside those sites. Four future fresh tests with one negative now reach the obstruction. For a smaller opener disjoint from B, answer negative and use four positives. An opener containing B is already positive. This leaves the six shapes touching B and the fresh triple. No surviving shape is known here to admit a short tree.

The next single-path target is **eight marks on 23 sites with four disjoint positive triples**. Four initial fresh tests with one negative give this state. Excluding an 18-test solution would force 23 under a four-triple quota by the same normalization argument.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
