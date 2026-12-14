# Exact cost of scanning fresh triples

**Hu–Hwang–Wang group testing · 13 December 2026 · local Lean result**

There are exactly d marked sites among 3d+2. One given triple B contains at least one mark. Each paid test asks whether a chosen pool contains any mark. A strategy must identify the entire marked set.

**For 2 ≤ d ≤ 8, the optimal worst-case cost is 3d−1 paid tests if the first d−1 tests use fresh triples.** Each triple must avoid B and all earlier tested sites on its path. Its identity may depend on all previous answers. The rest of the tree is unrestricted. The given information about B costs nothing. Height counts the longest root-to-leaf path.

Main theorem and path bounds · Replay record · Source hashes

| Marks | Sites | Paid scan | Optimal total | Answers forcing the lower bound, in any order |
|---:|---:|---:|---:|---|
| 2 | 8 | 1 | 5 | 1 negative |
| 3 | 11 | 2 | 8 | 1 negative, 1 positive |
| 4 | 14 | 3 | 11 | 1 negative, 2 positive |
| 5 | 17 | 4 | 14 | 1 negative, 3 positive |
| 6 | 20 | 5 | 17 | 1 negative, 4 positive |
| 7 | 23 | 6 | 20 | 1 negative, 5 positive |
| 8 | 26 | 7 | 23 | 2 negatives, 5 positives |

## What a shorter strategy must change

One path of the indicated form is sufficient. At eight marks, there are 21 ways to place the two negatives among seven tests. Each placement on its own forces height at least 23 if that path uses only fresh triples. The other branches can ask anything. A height-22 solver would have to break this pattern on **every** such path. This gives a precise filter for the next search, without assuming that an unrestricted solver begins with disjoint triples.

Two negatives remove six sites. The five positive answers and B leave six disjoint positive triples among twenty live sites. The 21,870 possible marked sets fit into 15 bits. Yet no adaptive pool-testing tree of height 15 can distinguish them. A verified strategy succeeds in 16. With just one negative, seven positive triples among 23 sites have 19,683 possibilities and admit a 15-test strategy. So forcing a second negative makes the remaining problem strictly harder.

| Theorem in GroupCutoff.Strategy.Sparse | Scope |
|---|---|
| adaptive_optimal | For every B of size three, an attaining strategy exists, and every solving strategy with an answer-dependent fresh scan obeys the bound. |
| optimal | An attaining strategy exists for each fixed ordered choice of disjoint triples. |
| route_lower, any_one_negative, any_two_negative | Only one path is constrained. A residual lower bound transfers in any order of its answers. |
| six_triples_eight, seven_triples_eight, six_triples_seven | Exact residual costs 16, 15 and 14 respectively, with two free sites and unrestricted subsequent tests. |

The [previous work](../joint/README.md) explains the exchange argument and search. The present proof closes the earlier formalization gap for this scan. The unrestricted cutoff and the previous 262/97 result are unchanged. This work is local.

## How the checker fits the proof into Lean

1. [Sparse states](../../../formal/testing-sparse/Sparse.lean) list positive rows as masks of sites. A state asserts hardness under every injective labelling into any ambient set of sites. The previous dense method could allocate 131,072 cells at 17 rows. Here the largest state has 20 sites.
2. The generator removes constant sites and visits high-frequency sites first. It translates each edge separately. Lean checks embeddings of actual solutions using [Route](../../../formal/testing-sparse/Route.lean). No theorem assumes that Python has found every constant site, symmetry or equivalent query.
3. [Packed](../../../formal/testing-sparse/Packed.lean) and [Samples](../../../formal/testing-sparse/Samples.lean) test a whole matrix of candidates at once. A site column uses one bit per 16-bit slot. Guard bits prevent carries when summing across sites. Adjacent candidates have to increase strictly in lexicographic order. Taking the masked column modulo 65,535 gives a proven lower bound on the number of set bits. Even wraparound could only lose a pruning opportunity.
4. [Sweep](../../../formal/testing-sparse/Sweep.lean) covers every pool by a binary traversal. Once the positive side exceeds its leaf capacity, all extensions fail. At a terminal pool the negative side may overflow too. Otherwise the checker needs an explicit hard child. [Exclude](../../../formal/testing-sparse/Exclude.lean) proves that the embedded child really answers the test as claimed, using disjoint row packings or a split on a site. [Judge](../../../formal/testing-sparse/Judge.lean) proves all three rules, including a one-test saving when another site lies in every positive row containing the pivot.
5. [The bridge](../../../formal/testing-sparse/Bridge.lean) embeds the hard family into any suitable live set. [The policy checker](../../../formal/testing-sparse/Policy.lean) verifies upper bounds in the other direction. A lower certificate can use any distinct valid subset to prove capacity overflow. For an upper certificate, the checker also proves the sample size equals the entire population and checks the guessed input at every leaf.
6. [Finish](../../../formal/testing-sparse/Finish.lean) handles individual testing and the case of one mark in each triple. Endgame covers the remaining cases with ten certified trees. The assembly combines both branches at every test and proves optimality.

## Replay

Keep this directory beside joint, stopping, escape and hhw-global-invariant. Run with Python 3.10 or newer from this directory.


The first command runs the independent labelled checker and regenerates all 97 generated Lean files in a temporary directory for hash comparison. The second also repeats discovery and performs the clean Lean audit. See requirements and measurements.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
