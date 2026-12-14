# Keeping one site free in adaptive group testing

**Hu–Hwang–Wang · 13 December 2026 · local research**

A positive test says that its pool contains a marked site. Suppose a block of a+1 sites meets each previous positive pool in zero or at least two places. We can charge a tests and still leave one chosen site from the block available in the smaller problem. This extra site makes a provable difference. In the example below it raises the lower bound from seven to the exact optimum of eight.

The [unrestricted cutoff](https://lefttosolve.com/biology/p/group-testing-hu-hwang-wang-cutoff) remains open here. The new prefix result rules out particular histories. We still need to show that a short strategy must encounter such a history, or find an obstruction for strategies that avoid them. The earlier all-d result of 262/97 is unchanged.

[Main lemma](../../../formal/testing-stopping/Reserve.lean) · [Exact example](../../../formal/testing-stopping/Eight.lean) · [Prefix obstruction](../../../formal/testing-stopping/Frontier.lean) · [Limit on proof search](../../../formal/testing-stopping/Exact.lean) · Replay

## 1. A transfer with one free site

Write F(U,d,L) for all d-subsets of available sites U that meet each pool in L. Negative pools have already been removed from U. M denotes the minimum worst-case number of further binary pool tests. On a full layer we use M(d,n), with n sites. Write L₀(P) for the pools disjoint from P.

Choose P ⊆ U with a = |P| ≤ d and y ∈ U outside P. Assume **every pool touching P contains at least two members of P ∪ {y}**. A strategy of height h on F(U,d,L) gives a strategy of height at most max(0,h−a) on

> F(U ∖ P, d−a, L₀(P)).

In particular, if the reduced problem needs b > 0 questions, the original needs at least a+b. The subtraction saturates at zero. This rule alone gives no additive conclusion for a singleton or empty residual family.

* [retained](../../../formal/testing-stopping/Reserve.lean) proves the general statement. Pools that meet the enlarged block only at y remain as constraints.
* [stop_retain](../../../formal/testing-stopping/Reserve.lean) uses a stopping set D and P = D ∖ {y}. In this case L₀(P) = L₀(D). The [earlier extraction](../../../formal/testing-hhw-global-invariant/Stopping.lean) removed all of D, leaving one fewer site. Its exact payment still helps when its exterior has one candidate.
* [dominates](../../../formal/testing-stopping/Reserve.lean) takes P = {x}. Every positive pool containing x must contain y. The converse is unnecessary.

**Why the extra site survives.** Restrict attention to inputs with at most one hole in P ∪ {y}. They automatically hit every pool touching P. For each selected x in P, first solve the restriction with x marked, saving one test. Delete the known x from the inputs and outputs, keep the same allowance of one hole and repeat. At the end the allowance on {y} is vacuous. Either status for y is permitted by the reduction. The remaining constraints may still determine it.

The saving in [pivot_save](../../../formal/testing-stopping/Pivot.lean) uses the first test touching the block. Swap x with a tested block member, take the positive child and undo the swap. Questions missing the block preserve the exchange conditions. At a last question missing the block, any surviving input containing x must fill the block, or an exchange gives two indistinguishable inputs. If two such inputs differ, moving x from one to an extra site of the other gives a third candidate. One question cannot distinguish three. [Retain.lean](../../../formal/testing-stopping/Retain.lean) proves that the restricted families support these moves and iterates the saving.

## 2. A strict example with 119 inputs

Take four marks on sites 0 through 9 and positive pools {0,1,2}, {0,3,4}, {1,3,5}. The block {0,1,3} meets each pool twice. Its members occur in three different pairs of pools. None of these three row signatures contains another.

| Lower bound | Calculation | Tests |
|---|---|---:|
| Counting | 64 < 119 ≤ 128 | 7 |
| Best single exchange weight | Maximum mass 119 over all cores and charges | 7 |
| Remove the whole block | 2 + M(2,7) | 7 |
| Retain any one member | 2 + M(2,8) | **8** |

[TriangleWitness.lean](../../../formal/testing-stopping/TriangleWitness.lean) proves M(2,8) ≥ 6. At depth five both children of the first split must fit in 16 leaves, so its negative answer leaves six sites. The resulting 15 candidates would need a split into 7 and 8. A negative answer has a triangular number of candidates, which rules this out. [Eight.lean](../../../formal/testing-stopping/Eight.lean) checks the input count, an explicit strategy of height eight and impossibility at height seven. Its four small subtree checks use kernel reduction. example.py independently computes the table and checks every eligible single whole-block deletion and every single dominance pivot with exact residual costs. Neither of these alternatives beats seven.

For a concrete prefix at d = 4, start with 14 sites and the first positive triple given for free. Obtain the other two positives and a negative test on the four sites outside the example. After those three paid tests only seven would remain in a height-ten strategy. This prefix is impossible in such a strategy.

## 3. An obstruction along a path

[Leu, Corollary 3.5 and Theorems 3.9 and 3.13](https://doi.org/10.1017/S1446181108000175) gives a sufficient target for the cutoff. For every d ≥ 2, show that on 3d+2 sites a given positive triple still leaves at least 3d−1 tests. We use the reduction as mathematical context. The local Lean files prove statements about decision trees and their residual families.

Suppose the height were at most 3d−2 and t tests have been paid. Include the given triple among the positive pools. Let D ⊆ U have size a+1, with a < d, and meet **every** positive pool at least twice. Assume |U| ≥ 3(d−a)+2+a. If the smaller unrestricted bound M(d−a,3(d−a)+2) ≥ 3(d−a) holds, then the remaining height h must satisfy

> h ≥ a + 3(d−a), hence t + 2 ≤ 2a.

Indeed the reduction leaves a full layer with at least 3(d−a)+2 sites. Restrict to exactly that many. The smaller bound can be an induction hypothesis. [prefix_obstruction](../../../formal/testing-stopping/Frontier.lean) makes the dependency explicit. Two cases have no outstanding hypothesis.

| Remaining marks | Size of D | Minimum available sites | Required inequality |
|---|---:|---:|---|
| 1, d ≥ 2 | d | d+4 | t+4 ≤ 2d |
| 2, d ≥ 3 | d−1 | d+6 | t+6 ≤ 2d |

The threshold on |U| is one site lower than whole-block extraction would give. The 119-input case sits exactly at the second threshold.

## 4. How much branching remains necessary?

[Budget.lean](../../../formal/testing-stopping/Budget.lean) defines a class of lower-bound proofs. The proposition Deny F h k rules out height h with at most k universal split steps on each proof path. Its soundness theorem is called denial. A split must refute at least one answer for **every** informative next pool. The other rules count inputs, use a robust exchange weight or transfer to a smaller family. A transfer saving q requires both a proof of the saving and a common set of at least q fixed marks that lifts every reduced input back to the original family. The old common-product extraction and the new retained-site reduction satisfy this condition.

This is a lower bound on proof depth in that class. It says nothing about how many individual tests a successful testing algorithm must perform, the number of lines of a Lean proof or the size of a shared graph.

Let n = 3d+2, h = 3d−2 and N = C(n,d) − C(n−3,d), the population after one positive triple.

1. [Ceiling.lean](../../../formal/testing-stopping/Ceiling.lean) propagates a support bound backward through arbitrarily many transfers and splits. It gives 2^h < 2^k N.
2. [Singleton.lean](../../../formal/testing-stopping/Singleton.lean) follows an informative singleton query at each universal split in the proof. Such a query always exists when two inputs differ. A negative answer removes a site, while a positive answer fixes a mark. Accounting for transfers and terminal exchange commitments yields some m ≤ k, r ≤ d ≤ u ≤ n with m+u ≤ n+r and

   > 2^h < 2^(m+r) C(u−r,d−r).

   Here m counts splits, u bounds available sites and r counts fixed marks after lifting. This argument applies to any family of d-subsets.
3. [Rate.lean](../../../formal/testing-stopping/Rate.lean) uses the binomial expansion of (1+2)^a to give 2^(h+n−d) 3^k < 4^k 3^n. Taking base-two logarithms at the stated target gives k > ((5−3 log₂3)d − 2 log₂3)/log₂(4/3), approximately 0.59058d − 7.64. The Lean proof uses integer powers.
4. [Exact.lean](../../../formal/testing-stopping/Exact.lean) removes the unknown intermediate parameters. Suppose k ≤ l and 2d+l ≤ n. Since u−r ≤ n−m, enlarge the binomial to n−m sites. For j = d−r, Pascal's identity gives C(a+1,j) ≤ 2 C(a,j) when a ≥ 2j. Thus m can be raised to l. Adjacent terms in 2^(d−j) C(n−l,j) have ratio (n−l−j)/(2(j+1)). Choosing b ≤ d with 3b ≤ n−l+1 and n−l ≤ 3b+2 maximizes the expression. The necessary condition is

   > 2^h < 2^(l+d−b) C(n−l,b).

For d = 1000, h = 2998 and n = 3002, choose l = 597 and b = 801. **Lean proves k ≥ 598** for every such denial, even without requiring a triple. It checks the false strict inequality at 597 and the true numerical inequality at 598 by rewriting the binomial as a quotient of factorials. There is no construction here of a proof attaining 598.

| d | Population bound on k | Singleton bound on k |
|---:|---:|---:|
| 20 | 6 | 12 |
| 100 | 27 | 62 |
| 1,000 | 249 | 598 |

bounds.csv reports the two necessary conditions separately. bounds.py scans integer m up to d, maximizing over r at each m. For r > m, the upper bound using u ≤ n decreases with r since 2(d−r)/(n−r) ≤ 1. At r ≤ m, use u−r ≤ n−m. The ratio of consecutive weights is 2(d−r)/(n−m−d+r+1). The script checks the neighbors of the maximizing index. Both bounds apply, so use the larger one.

**Consequence.** Adding more reductions of the stated transfer type alone cannot produce bounded proof depth independent of d. An induction that calls an unrestricted lower bound on an entire smaller layer as a lemma can go beyond these rules. A useful next target is a path dichotomy. Track the smallest block meeting every positive pool twice and the number of sites already eliminated by negative tests. Either force the prefix obstruction before too much of U is lost, or exploit the structure of the histories that keep every such block large. No such dichotomy has been proved.

## 5. Finite validation and costs

compare.py enumerates six labelled sites, d from 2 to 5 and zero to two additional positive pools, with or without a required initial triple. It removes redundant supersets, skips families with fewer than two candidates and keeps one representation per distinct family at each d. Different encodings of a family can expose different reductions. The two suites overlap. The baseline is exact minimax over all labelled queries. Each reduction gets one step followed by **exact minimax on the residual**, plus the option of using the original counting bound. The numbers are matches to the true optimum.

| Method | Initial triple | No required row |
|---|---:|---:|
| Distinct families | 1,677 | 2,158 |
| Counting | 1,453 | 1,759 |
| Best single robust exchange weight | 1,536 | 1,842 |
| Whole-block extraction | 1,475 | 1,781 |
| Equal signatures, one pivot | 1,596 | 1,977 |
| Stopping set retaining one site | 1,614 | 1,977 |
| One-direction dominance, one pivot | 1,659 | 2,157 |
| General retained-site rule | **1,659** | **2,157** |

The initial-triple scan checked 53,634 admissible choices of P and y. Dominance improved on the best of equal signatures, whole-block extraction and direct weight in 45 families. The ten-site case is where moving a block together adds power beyond one dominance pivot.

search.py separately looks for proofs on the actual positive-triple boundary, without the residual minimax oracle. It tries increasing budgets with a limit of 150,000 visits per attempt. It exports only reachable non-counting nodes. Each table entry gives the split depth and the number of exported nodes.

| d | Exchange weights | Add equal signatures | Allow dominance |
|---:|---:|---:|---:|
| 3 | 4 / 11 | 3 / 9 | 3 / 9 |
| 4 | 7 / 334 | 6 / 140 | 6 / 188 |

These are the first successful budgets for this search. At d = 4, the successful attempts visited 1,302, 9,998 and 16,521 states respectively. Equal signatures gave the smallest graph. The extra pivots increased search cost. This experiment does not measure the earlier 26,174-node checker.

check.py imports neither the search nor the minimax code. It regenerates each root, checks the actual exchanges and mobility of candidates, verifies every commitment load, and checks the transpositions generating each symmetry class before covering every representative split. It rejects a deliberately inflated load or invalid pivot in each graph. The six exported graphs and the aggregate comparisons are Python evidence. There is no Lean decoder for these JSON graphs here.

## 6. Reproduction and context

Keep this folder beside [hhw-global-invariant](../hhw-global-invariant/README.md). From this folder with Python 3.10 or newer, run one of the following commands.


The first verifies the stored graphs. The second regenerates all numerical files, the six graphs and Eight.lean in a temporary directory, requires byte equality and runs the independent verifier. The third also runs audit.py, a clean build with warnings fatal, the suite's forbidden-token scanner and a nonce-protected axiom probe. Set H1_ROOT to the Lean project, LEAN_BIN to the Lean 4.33.1 executable and LEAN_PACKAGES to the directory of built Lake packages containing mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. The defaults use the local Mac locations. HHW_BASE optionally selects an equivalent source directory for the earlier modules.

The clean local run checked 27 modules and 136 named theorems, including 58 here. Only Classical.choice, Quot.sound and propext occurred. See the verification record. The project regression tests are separate from the theorem audit.

The name “stopping set” uses the [zero-or-at-least-two incidence condition from erasure decoding](https://arxiv.org/pdf/1102.3173#page=5). The adaptive strategy transfer needs the separate exchange and mobility proof above. Compare the [earlier pair simulation](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/277) and [two triangular families on an exceptional path](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/365). This report makes no priority claim and records no new public submission.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
