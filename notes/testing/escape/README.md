# Paths that escape the stopping-set obstruction

**Hu–Hwang–Wang group testing · 13 December 2026 · local research**

A putative short strategy has to open at least **d−1 additional pools of three or more available sites on one actual input**. Each receives a positive answer and must avoid all unresolved pools and all their already chosen representatives at the time it opens. The argument assumes the smaller unrestricted lower bounds. It does not require a predetermined order of tests. A resolved pool releases its unchosen sites, so the new pools need not be pairwise disjoint over the entire run.

This narrows the unrestricted problem. A scan of disjoint triples genuinely evades the local obstruction. It can still fail for other reasons. We prove that it fails at five marks even though every branch has enough leaves by raw counting. For larger d the key remaining issue is how the two answers to a test can be handled together.

[Path theorem](../../../formal/testing-escape/Forced.lean) · [Disjoint scan](../../../formal/testing-escape/Packing.lean) · [Five-mark gap](../../../formal/testing-escape/Spectrum.lean) · Graph replay · Verification

## 1. The target and the hypothesis

A hidden set contains exactly d marked sites. A pool test returns one bit, positive if the pool contains at least one mark. A strategy must identify the entire set. Let M(d,n) denote its optimal worst-case number of tests with n available sites.

[Leu, Corollary 3.5 and Theorems 3.9 and 3.13](https://doi.org/10.1017/S1446181108000175) gives a sufficient target for the [unrestricted cutoff](https://lefttosolve.com/biology/p/group-testing-hu-hwang-wang-cutoff). On 3d+2 sites, with a positive triple B given free, show that the remaining height is at least 3d−1 for d ≥ 2. We examine what a tree of height at most 3d−2 would have to do. The smaller-row hypothesis means M(j,3j+2) ≥ 3j for each 0 < j < d, on arbitrary available subsets. This is the hypothesis one would have in an induction. The reduction from the literature is separate from the local Lean proofs.

[Three.lean](../../../formal/testing-escape/Three.lean) proves the third lower row using the earlier first two rows. Thus the [four-mark path theorem](../../../formal/testing-escape/Four.lean) has no smaller-case premise. The unrestricted theorem for all d and the earlier 262/97 result are unchanged. No priority claim or new public submission is made here.

## 2. From one stopping set to several colors

Let U be the remaining sites after deleting the negative pools. Each previous positive row must meet the hidden set. Choose a set A of c sites to mark without charging any tests. Outside A choose disjoint color classes. Require each row missing A to have two available sites of some one color. Different rows can use different colors. Write

> q = Σ over classes D of (|D|−1).

This is the decrement in the number of colors when unlisted sites each have their own color. The [retained-site lemma](../../../formal/testing-stopping/Reserve.lean) gave a single class. Here [color_extract](../../../formal/testing-escape/Color.lean) proves that a tree of height h yields a tree on the **entire** layer with |U|−c−q sites and d−c−q marks in at most max(0,h−q) tests. To remove one class, discard its doubly hit rows and delete all its sites from each remaining row. Those rows still have their other witnesses. All but one site of this class can be charged. Iterate. The c sites in A only count as fixed marks.

For c+q ≤ a < d, one may condition on a further a−c−q marks in the free layer, saving one test each. If |U| ≥ 3(d−a)+2+a and the smaller row for d−a holds, [mixed_bound](../../../formal/testing-escape/BudgetColor.lean) gives

> h ≥ a−c + 3(d−a).

After t paid questions, the short-tree budget requires **t+2 ≤ 2a+c**. Equivalently, with z sites eliminated, a contradiction is available if z ≤ 2a and 2a+c ≤ t+1. A paid color identification costs two in this test, while an uncharged fixed site costs three. A positive residual cost is essential to using height subtraction additively.

### Geometry of surviving histories

* **Overlap.** Suppose there are a+1 positive rows, each with at least two available sites, after 2a tests. Under the room and row assumptions above, two distinct rows cannot share a live site. Fixing that site covers both, and each other row costs at most one color identification. [Overlap.lean](../../../formal/testing-escape/Overlap.lean) also bounds how many rows must miss any proposed fixed set.
* **Connected components.** With at most a rows of width at least two and child height below a+3(d−a), the next question can meet each component of the live incidence graph at most once. A path joining two queried sites lets us identify consecutive sites along the path, then spend at most one merge per remaining row. The positive answer would have an affordable coloring. The negative answer must either leave a row of width below two or remove enough sites to violate the room condition. If every current row has width at least three, only the latter is possible. See [Merge.lean](../../../formal/testing-escape/Merge.lean) and [Trail.lean](../../../formal/testing-escape/Trail.lean).
* **First questions.** The first paid pool has at least three live sites and meets B at most once. If it meets B at x and is positive, the next question must avoid x and again have at least three live sites. A further positive containing x or a small negative would leave both earlier pools satisfied by fixing x alone.

## 3. Forcing a branch without changing the hidden input

The state consists of c fixed marked sites, k disjoint unresolved positive pools of size at least three, and a = c+k. Let e count all negative replies plus tests answered positively by an already fixed representative. Start with B, a = k = 1 and c = e = 0. Before the next question the paid depth is a−1+c+e. Write σ = |U|+2e−(3d+2). We keep σ ≥ 0.

| Next question | Answer and update |
|---|---|
| Touches an already fixed site | Positive. Increment e. |
| Otherwise touches an unresolved pool | Positive. Select one touched site from one pool as a fixed mark. Retire just that pool, increase c by one and decrease k by one. |
| Avoids both and removes at most 2+σ sites | Negative. Remove its live sites, increase e by one. |
| Avoids both and would remove more than 2+σ sites | Positive. Open its live part as a new unresolved pool. Increase a and k by one. |

In the second case the unchosen sites can be used again. A representative is a restriction chosen for the proof. The strategy need not have discovered it.

**Why the process continues.** As long as a < d, the color bound with one pair in each unresolved pool gives remaining height at least k+3(d−a). The total budget therefore requires e < a. Since e increases by at most one, the proof can apply the bound on arrival even in the limiting case e = a. A leaf before saturation is impossible. If 1 < a < d and k > 0, keep one unresolved triple instead of paying for it. [Project.lean](../../../formal/testing-escape/Project.lean) and [Restart.lean](../../../formal/testing-escape/Restart.lean) save one more unit of slack, forcing e ≤ a−2. The restart argument asks that triple first on the smaller unrestricted layer. Its negative branch can use individual testing.

**Why this is one run.** Stop at a = d. All fixed sites together with one representative per remaining pool give d distinct marks. [Islands.lean](../../../formal/testing-escape/Islands.lean) constructs such a witness. Induction back through the actual tree proves that the same X satisfies every earlier restriction and gives the recorded answers. The path records at most d−2 negative or redundant steps in total before saturation. The final opening may occur strictly before a leaf.

[Width.lean](../../../formal/testing-escape/Width.lean) extracts the simpler consequence that a strategy having fewer than d−1 positive questions of size at least three on every input needs height at least 3d−1 under the smaller-row hypothesis. The free triple does not count. The stronger trace records live sizes, current disjointness and the explicit spare-space test.

## 4. What can still escape?

Test disjoint triples on the remaining sites until d triples including B have been scanned. At a prefix let r be the number of positives including B and b the number of negatives. Then t+1 = r+b and z = 3b. Every proposed coloring and set of fixed sites has c+q ≥ r. Removing one representative from every class leaves a hitting set together with the fixed sites, and disjoint rows need distinct hits. For a local contradiction one would need

> r ≤ a, 3b ≤ 2a, 2a+c ≤ r+b.

These force both r ≤ b and 2b ≤ r, impossible here. [Packing.lean](../../../formal/testing-escape/Packing.lean) proves this obstruction to the method. A scan is only a prefix of a strategy. It has no guarantee of identifying the input within the total budget.

### Counting the surviving inputs

After the scan the remaining problem has r positive triples and two free sites. The number of inputs is

> N(r,d) = [x^d] (1+x)² ((1+x)³−1)^r.

The remaining height is 2d−1. Each positive triple contributes one, two or three marks with multiplicities 3, 3 and 1. At fixed f = 2 free sites the recurrence is

> N(r+1,d) = 3N(r,d−1) + 3N(r,d−2) + N(r,d−3).

With weight 4^d, the normalized coefficients sum to **61/64**. Three successive base cases suffice to propagate an upper bound. [Envelope.lean](../../../formal/testing-escape/Envelope.lean) proves the recurrence and the following bounds for all r, using exact integers.

| Threshold | Bound on N(r,d) | Consequence |
|---|---|---|
| d ≥ 5 | 4^d/2 | Every terminal population fits the leaf count. Earlier scan prefixes fit too, by summing over remaining outcomes. |
| d ≥ 12 | 4^d/4 | Even half the remaining leaf capacity suffices for the population. A check that only follows the negative child and counts the positive child cannot reject such a terminal state. |

In the second case a test of the complement of any candidate isolates it on the negative side. All other inputs fit the positive capacity. Constant-size families are immediate. This illustrates exactly what is lost by ignoring the structure inside the positive answer.

### A second obstruction from missing branch sizes

With five marks take four positive triples and one negative triple. The remaining 14 sites have 486 candidates and nine tests. A first negative branch must contain 230 to 256 candidates. Only **243** is attainable. Its next negative branch needs 115 to 128, and **none** of those sizes is attainable. [Spectrum.lean](../../../formal/testing-escape/Spectrum.lean) proves this for arbitrary disjoint triples, by considering the surviving sizes of each of the four triples and the two free sites after any deletions.

The same principle proves the unrestricted three-mark row. The first paid pool after a free positive triple must have at least three sites. Capacity then forces it to be a disjoint triple. Its positive answer leaves 63 candidates which need a split of 31 and 32. Both sizes are missing.

scans.py independently checks terminal scans for 2 ≤ d ≤ 14. A state records how many triples have three sites left, how many have at least two, and how many free sites remain. Deletions decrease these three coordinates. Every smaller sorted profile is realizable by retaining subsets of the original sites. The recursion follows the negative child through arbitrary further deletions while charging only leaf capacity on the positive side. It rejects some terminal branch exactly for d = 2, 3, 4, 5 in this range. The all-d bound from 12 onward and the finite test for 6 through 11 delimit this tactic. The small computed table is here.

### Preserving both children goes one mark further

At d = 6 consider five positive triples, one negative triple and two unused sites. This leaves 1,701 candidates and height 11. Up to permutations within and between triples only two first questions can respect capacity on both sides. Each takes one triple member together with one or both free sites. Their negative populations are 891 and 729. Both splits also survive a second level of capacity checks.

A four-level two-child refutation succeeds. exhaust.py generates the attainable answer sets by taking unions of the individual sites' incidence columns. It prunes positive branches already over capacity and merges equal answer sets. six_check.py reconstructs the candidates independently and checks **all 131,072 labelled pools at each of 1,234 states**, including repeated and uninformative cuts. For every informative cut at least one child exceeds capacity or has already been refuted at the correct height. Constant questions can be removed from a shortest strategy. The certificate passed 161,742,848 state–pool checks, including 26,267 balanced cases. A preliminary search using symmetries omitted permuted children required by the labelled verifier. The stored certificate was regenerated without that shortcut.

This is Python evidence against the **disjoint scan opening** at six marks. The height budget is the one after a free positive triple and five further triple tests. The conclusion does not cover arbitrary openings. At four marks a different argument in [Four.lean](../../../formal/testing-escape/Four.lean) constrains arbitrary openings under the short-strategy assumption.

**Next target.** Treat the two residual populations as a coupled pair. For r = d−1 disjoint positive triples there is exactly one mark beyond the one-per-pool minimum. After deletions leave sizes a₁,…,aᵣ and f free sites, the population is

> (∏ aᵢ) · (f + ½ Σ(aᵢ−1)).

The extra mark can occupy a free site or double up one pool. A new positive answer gives the difference between two such counts. This suggests tracking the allowed pairs of surviving sizes in each triple, before and after removing a crossing pool, with the same next question acting on both. The first test past the successful refutation is d = 7, r = 6. For larger d the worst r need not be d−1, so more than one extra mark will eventually be needed.

### A control at seven marks

For six positive triples, two free sites and seven marks, this partial tree routes all 5,832 inputs into 245 nonempty groups after at most eight tests. Their sizes range from 16 to 32. At height 13 this leaves capacity 32 even if all early stops are padded to depth eight. A refutation based only on applying the split and counting rules for eight levels cannot work here. The separate replay checks the concrete tree without symmetry assumptions. A search for a ninth level reached its 95,000-state budget without a conclusion. The continuation cost on the small groups is unknown.

## 5. What carried over from other fields

| Research area | Source and useful idea | Translation, test and limit |
|---|---|---|
| Hypergraph coloring | [Bujtás and Tuza](https://arxiv.org/abs/1310.7964) compare the upper chromatic number with double transversals. | One double transversal uses a single repeated color. Several disjoint colors lower the cost on 10,427 archived nodes. The strategy extraction needs a separate proof. |
| Phylogenetic reconstruction | [Parvini and Fernández-Baca](https://arxiv.org/abs/2104.02103) describe a no-rainbow condition for the complement of decisiveness in the four-uniform case. | A repeated color witnesses a positive row. Allowing different repeated colors in different rows makes a partition search possible. Our rows have varying sizes, unbounded color count and optional fixed sites. The biological equivalence does not transfer. |
| Error-correcting codes | [Price and Hall's survey](https://arxiv.org/abs/1705.05996) discusses stopping sets in graph-based decoding. | A row with one remaining entry breaks the two-hit rule. Fixing that site repairs the proof at cost three. The scan found 436 positive-history nodes where only the mixed construction is available. The decoding setting has different observations. |
| Adaptive online packing | [Balogh et al.](https://arxiv.org/abs/1708.03228) develop fully adaptive adversarial constructions. | Wait for a query to meet an unresolved group before naming its representative. The backwards witness proof checks that this is compatible with one static input, a requirement that online arrivals need not meet. |
| Network traffic control | [Le Boudec and Thiran](https://leboudec.github.io/netcal/) study deterministic traffic bounds. | The variable σ acts like unused allowance. An inexpensive negative reply replenishes the amount available for a later, larger negative reply. The bound is on this one prefix process, with no stochastic or steady-state assumption. |
| Statistical mechanics | [MIT's grand canonical ensemble notes](https://ocw.mit.edu/courses/8-08-statistical-physics-ii-spring-2005/8fc1b022e964e44ab41b87b5f8cd45cf_grand_canonical.pdf) organize fixed-particle counts as coefficients in a series in fugacity. | Each triple is a three-site cell with one to three occupied sites. Removing its empty term gives 3x+3x²+x³. At x = 1/4 its weight is 61/64. This yields the all-d counting envelope. Crossing queries couple cells and prevent simple factorization. |

These connections motivate the tools used here. The sources do not assert the path theorem or the numerical results in this report.

## 6. Historical certificate benchmark

Coloring search · Concrete witnesses · Independent verifier · Graph projection

We processed all 26,174 nodes in the three archived graphs, with 669 distinct incidence profiles after clipping multiplicities to two and omitting sites in no row. At most two equivalent sites are needed for a repeated-color witness. For each subset of rows, compute the minimum number of sites that hit them once and twice. For a block of rows the cost is the double-transversal size minus one. Minimize the sum of those costs over partitions of the rows. If chosen site sets overlap, merging the corresponding classes cannot increase cost. Conversely a coloring partitions the rows by assigning each to a witnessing color. For fixed sites, remove all rows they cover before forming the remaining classes. This gives the tradeoff between fixed count and paid cost. A separate enumeration over all partitions and fixed sets agreed on 2,050 systems of up to four sites and four distinct nonempty rows.

For actual graph checks, compose.py materializes disjoint site sets. Each site index refers to the ordered nonzero membership masks with up to two copies per mask. After extraction there are m = |U|−c−q sites, j = d−c−q marks and b = h−q tests. Direct counting rejects C(m,j) > 2^b. A further step takes any integer k with

> C(m,j) > 2^(b−1) + C(k,j).

The positive child holds at most 2^(b−1) candidates. Thus the negative answer leaves at least k+1 sites. Reduce to that threshold and repeat. [Capacity.lean](../../../formal/testing-escape/Capacity.lean) proves the generic rule. It also proves the specialized positive-triple bound at the archived 12-site, four-mark node using the new third row.

The independent verifier found 358 direct population certificates, 565 needing one negative step, 162 needing two, and the specialized 12-site case. All 1,086 refer to test nodes. Of these, 218 overlap the prior selections. Corruption checks rejected 1,813 mutations. Counting covered nodes without recomputing reachability would overstate the savings.

| Cumulative rules | Reachable nodes | Links | Split cases |
|---|---:|---:|---:|
| Original | 26,174 | 57,023 | 389,798 |
| Four comparisons | 26,027 | 56,324 | 365,325 |
| Plus earlier exchange weights | 25,896 | 55,767 | 358,133 |
| Plus direct color certificates | 25,780 | 55,303 | 354,582 |
| Plus one negative step | 25,556 | 54,426 | 347,124 |
| Plus two negative steps | 25,521 | 54,200 | 344,911 |
| Plus the 12-site case | **25,520** | **54,199** | **344,907** |

These are projected graph counts using the archived roots and existing selections. The net gain over the preceding projection is 376 nodes and 13,226 split cases. The prior 559 exchange witnesses are an input to this comparison. The general statements have Lean proofs. The JSON instances, graph closure and labelled six-mark certificate are checked by Python. An implementation in the original Lean profile checker and a timed rebuild remain open.

## 7. Replay

Place this directory beside [stopping](../stopping/README.md) and [hhw-global-invariant](../hhw-global-invariant/README.md). Use Python 3.10 or newer. From this directory run


The first command regenerates six numerical artifacts in a temporary directory and checks their exact bytes. The second also builds the Lean source dependencies from scratch, treats warnings as errors, scans for forbidden tokens and runs the H1 nonce-protected axiom check. It uses the [same Lean toolchain and package paths](../stopping/README.md#6-reproduction-and-context) as the earlier work. The verification record lists the exact modules and hashes. No network access is needed after the dependencies are in place.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
