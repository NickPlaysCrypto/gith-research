# Paying for both branches in adaptive group testing

**Hu–Hwang–Wang · 13 December 2026 · local research report**

**Recommendation.** Add a triangle rule and a four-cycle rule to the cell checker. They use one and five population counts respectively and account for **129 of the 131** additional graph nodes removable by the larger search. For the open theorem, pursue the common-completion argument in §5. Section 4 proves a ceiling that any method based on a single replacement count must respect.

Lean audit · Projected graph changes · 502 cycle witnesses · All 559 witnesses · Reproduction script

The model has exactly \(d\) marked sites. A deterministic adaptive test asks if a pool intersects the marked set. The desired worst-case depth is \(n-1\) when \(0<d<n\le3d\). By [Leu, Corollary 3.5 and Theorems 3.9 and 3.13](https://doi.org/10.1017/S1446181108000175), it suffices to rule out height \(H=3d-2\) on \(3d+2\) sites given one free positive triple \(B\), for every \(d\ge2\). The distinction from the promise of **exactly one** mark in \(B\) is essential.

**Evidence.** Lean 4.33.1 checked 117 named theorems in 24 modules, including 69 in the 16 new modules in the Global namespace. Only propext, Classical.choice and Quot.sound occurred. This includes the general inequalities, root obstruction, two finite examples, local tables and five-count identity. The large graph scan and changes in reachable nodes are independent Python computations. The profile-to-table conversion for those 559 records still needs a Lean implementation. The existing checker is unchanged. The all-\(d\) result at \(262/97\) does not advance here. No priority or publication claim is made.

## 1. The invariant

After a history let \(F\) be the remaining candidate family. Choose an interior set \(D\) and an integer \(q\ge0\). Group candidates \(X\) by their exact exterior \(y=X\setminus D\). Include only proper interiors, those missing at least one member of \(D\). For every tag choose a nonnegative integer lower bound

\[
 w_y\ \le\ m_y(q)=\min_{\substack{T\subseteq D\\ |T|\le q}}
 \#\{X\in F:X\setminus D=y,\ D\nsubseteq X,\ T\subseteq X\}.
\]

The adversary can commit to keeping up to \(q\) sites while preserving \(w_y\) options for *every* tag. The basic certificate and its local optimum are

\[
  2^q\sum_y w_y\le 2^h,\qquad
  W(F)=\max\left\{|F|,\ \max_{D,q}2^q\sum_y m_y(q)\right\}.
\]

Here \(h\) is the remaining worst-case height. For a test touching \(D\) and \(q>0\), answer yes and commit to any one touched site. Every tag still has its guarantee for \(q-1\) commitments. A test missing \(D\) partitions the tags exactly between its two children. At zero commitments use leaf counting. At a leaf, a positive load with a remaining commitment is impossible because a unique candidate misses a site. This proves the bound by induction. A full interior would invalidate the last step. See [Fibre.lean](../../../formal/testing-hhw-global-invariant/Fibre.lean).

**Exchange distance and rank.** Let \(U\) be the available sites after negatives and let \(P\) list all earlier positive rows, including any free promise. In this specialization \(F\) consists of all \(d\)-subsets of \(U\) hitting every row. For \(D\subseteq U\), \(y\subseteq U\setminus D\), and \(|y|\le d<|D|+|y|\), define

\[
 k_y=|D|+|y|-d,\quad
 M_y=(1_{i\in p})_{p\in P,\ p\cap y=\varnothing,\ i\in D},\quad
 r_y=\operatorname{rank}_{K} M_y .
\]

The distance \(k_y\) counts omitted interior sites. For \(|D|=d\) it is the usual number of exchanges. Discard a tag if an unmet row has no interior site. An inclusion-minimal hitting set has a private row for every selected site. Those rows exhibit an identity minor, so its size \(c_y\) is at most \(r_y\) over **any field**. Keeping that cover and \(T\), then choosing the omissions freely, gives

\[
 \binom{|D|-r_y-q}{k_y}
 \le \binom{|D|-c_y-q}{k_y}
 \le m_y(q).
\]

An impossible choice contributes zero. Rank measures how many positions we may need to reserve. Counting exact completions allows the chosen cover to depend on \(T\). See [Incidence.lean](../../../formal/testing-hhw-global-invariant/Incidence.lean). For a concrete strict gain, [Example.lean](../../../formal/testing-hhw-global-invariant/Example.lean) uses 13 four-mark inputs on six sites hitting two disjoint pairs. With five interior sites, \(q=2\), the two tags retain 3 and 2 completions. Weight 20 rules out height 4.

**Global accounting.** For a fixed path, combine a continuing certificate \(L\) and a discarded sibling certificate \(S\) by \(\max(W(F),2\max(L,S))\), starting at the terminal node. Equivalently, if \(S_i\) is the sibling after test \(i\), indexed from 1, and \(F_i\) is the retained family, then
\[
  2^H \ \ge\ \max\left\{\max_{i\ge0}2^i W(F_i),\ \max_{i\ge1}2^i W(S_i)\right\}.
\]
A sibling is a disjoint subproblem, and its depth already includes all earlier tests. At an unknown root the prover must cover **every** possible test. One can choose a different failing child for each test. [Tree.lean](../../../formal/testing-hhw-global-invariant/Tree.lean) proves soundness under counting, the fibre bound, subfamilies, universal branching and arbitrary paths.

One explicit consequence follows a fixed feasible marked set \(A\). After \(t\) paid tests, let \(r<d\) be the rank of all earlier positive rows restricted to \(A\). If the next answer is negative and removes \(b>0\) fresh sites, use one replacement into each such site in its positive sibling. Each replacement hits the new row. Take \(q=d-1-r\). [Ledger.lean](../../../formal/testing-hhw-global-invariant/Ledger.lean) proves the path recurrence with sibling weight \(b\,2^{d-1-r}\). Consequently
\[
 H\ \ge\ t+d-r+\lceil\log_2 b\rceil .
\]
For negative answers indexed from \(j=0\), write \(t_j=j+p_j\), with \(p_j\) earlier paid positives. The initial triple contributes at most one extra rank. Summing the resulting geometric upper bounds over the \(L\) negatives gives the paper corollary
\[
 \sum_{j:\,r_j<d} b_j\,2^{p_j+1-r_j}
 \ \le\ 2^{H-d+2}(1-2^{-L}).
\]
Only the same path may supply these ranks. A dependent positive doubles the later charge while a new independent row can offset it.

## 2. What happens at the last single-mark split

Let \(S\) be all parent candidates with exactly one mark in \(B\). Suppose one child retains a nonempty set \(M\) of multiple-mark candidates and no singles. Put \(k=\min_{A\in M,C\in S}|A\setminus C|\), assuming \(S\ne\varnothing\).

**The sibling contains the entire feasible open radius-\(k\) neighbourhood of \(S\).** A closer retained multiple would contradict minimality. Every single is already in the sibling. For any core \(D\), a tag satisfying \(|y\cap C|>d-k\) for some \(C\in S\) certifies membership of all its completions in that sibling. The centre may change with the tag. Each tag is counted once even when balls overlap. [Interval.lean](../../../formal/testing-hhw-global-invariant/Interval.lean) transports the full rank and exact bounds through this neighbourhood. [Exchange.lean](../../../formal/testing-hhw-global-invariant/Exchange.lean) and [Sibling.lean](../../../formal/testing-hhw-global-invariant/Sibling.lean) are the earlier one-exchange results.

A useful closed form follows on paper. Fix a nearest \(A,C\), put \(I=A\cap C\), \(D=A\setminus C\), \(E=C\setminus A\), \(m=|U\setminus A|\). Reserve a cover of size \(c\) in \(D\) for rows missed by \(I\), including the promise when needed. For \(0\le q\le k-c\) let \(s=k-c-q\). For a tag \(I\cup J\), with \(J\subseteq U\setminus A\) and \(J\cap E\ne\varnothing\), every completion is in the sibling. Summing all layers and applying Vandermonde gives
\[
 2^q\sum_{j\ge1}\left[\binom{m}{j}-\binom{m-k}{j}\right]\binom{s}{j}
 =2^q\left[\binom{m+s}{s}-\binom{m-k+s}{s}\right].
\]
This is a lower bound on required sibling capacity. Using the rank instead of \(c\) is valid when \(q\) is in range. This formula does not add the singleton count a second time.

## 3. Which incidence patterns actually paid

The historical graph encodes each site by the bit mask of rows containing it. scan.py checks a necessary condition for each possible \(q>0\). Every \(q\)-subset of a successful core must itself occur in more than \(2^h/2^q\) candidates. Moreover the core must have at least \(q+1\) sites. The search discarded 10,507 nodes by the ambient binomial bound, 4,843 by support, and 4,281 because no supported clique of size \(q+1\) existed. fullscan.py explored 41,623 cliques at the other 6,543 nodes, subtracted whole-core inputs and evaluated 1,773 surviving possibilities exactly.

Independent verification enumerated exterior subsets of the nonfree sites and interior patterns directly, using binomial coefficients only for the free sites. **559** profiles crossed their capacity threshold, while their ordinary counts stayed below or at capacity. They split as 423 in all.json, 111 in more27010.json and 25 in edge262.json. None coincide with the previous 875 selections. These are sufficient certificates, not claims of optimality among all lower-bound methods. Cycle counts below classify the highest-weight witness retained per node, with ties resolved by the search order.

| Replacement leaves in the archived graph | Reachable nodes | Local references | Explicit split instructions |
|---|---:|---:|---:|
| Original | 26,174 | 57,023 | 389,798 |
| Earlier four-comparison rule | 26,027 | 56,324 | 365,325 |
| New exact weights only | 26,043 | 56,466 | 382,606 |
| Earlier rule plus triangles and squares | 25,898 | 55,788 | 358,704 |
| Earlier rule plus all 559 | 25,896 | 55,767 | 358,133 |

These are reachability projections from the same pinned roots, omitting outgoing references and splits at new leaves. Many descendants are still needed elsewhere. The table excludes costs of implementing and validating each new leaf. It makes no Lean runtime prediction. See the closure calculation.

### From 502 witnesses to two formulas

Draw a vertex for each selected positive row and an edge for each core site belonging to two rows. In 78 winning witnesses the edges form a triangle, in 424 a square, and in 16 a pentagon. The remaining 41 have other shapes. A cycle in the selected columns can have additional exterior sites meeting its rows.

Write \(N_j(R)\) for the number of exterior \(j\)-sets hitting every row outside the cycle and also the specified cycle rows \(R\). Take \(\mathcal E\) to be all cycle rows. In a square let \(R_0,R_1\) be the two pairs of opposite rows. Then the exact weights for the selected cores are

\[
 W_\triangle=4N_{d-2}(\varnothing),\qquad
 W_\square=2\left[N_{d-1}(\mathcal E)+N_{d-2}(\varnothing)
  +N_{d-2}(R_0)+N_{d-2}(R_1)+3N_{d-3}(\varnothing)\right].
\]

* In a triangle any two sites hit all three rows. Committing to two sites preserves one completion.
* In a square commit to one site. With one retained site, the minimum is one if the exterior covers all cycle rows and zero otherwise. With three retained sites there are always three completions. With two, the minimum is one plus the number of opposite pairs fully covered by the exterior. This follows by inspecting which adjacent row pairs remain unmet.

[Triangle.lean](../../../formal/testing-hhw-global-invariant/Triangle.lean), [Cycles.lean](../../../formal/testing-hhw-global-invariant/Cycles.lean), [Templates.lean](../../../formal/testing-hhw-global-invariant/Templates.lean) and [Five.lean](../../../formal/testing-hhw-global-invariant/Five.lean) prove the local minima, a transport rule and the five-sum identity. closed.py reproduced all 502 weights using the closed forms. Using the one guaranteed matching per commitment and all eligible triples gives 265 square hits. Using the exterior-dependent terms recovers the other 159. For these **same** cores and commitment depths, neither the binary rank nor the minimum-cover formula alone crossed threshold in any of the 502 cases. See motifs.py. This comparison does not rule out other cores or parameters for rank.

**Practical implementation order.** Match a cycle, check all four selected column masks and multiplicities, remove exactly the chosen sites, then count the residual families. Preserve all rows outside the cycle. The missing formal bridge must build the local encoding and its inverse on the profile, establish the exterior counts and produce the checker's Bad judgement. Then run both checker builds against the pinned roots. The 57 other witnesses save only two more reachable nodes here.

## 4. A proved obstruction near the root

The number of positive-triple inputs is \(N=\binom{3d+2}{d}-\binom{3d-1}{d}\). For every descendant \(F\), including after arbitrary restrictions, **\(W(F)\le N\)**. For \(q>0\) and positive weight, fix just one \(q\)-set of commitments. Every counted completion contains it. Therefore
\[
  2^q\sum_y m_y(q)
  \le 2^q\binom{3d+2-q}{d-q}
  \le 2\binom{3d+1}{d-1}\le N.
\]
The middle inequality follows from the ratio of successive terms. The last follows from Pascal's identity. For \(q=0\) use ordinary counting. [Barrier.lean](../../../formal/testing-hhw-global-invariant/Barrier.lean) proves all three inequalities.

This is an upper bound on the **power of the certificate**. It gives no upper bound on the actual optimal height. With \(H=3d-2\), a search ending only in such weights needs more than \(H-\lceil\log_2 N\rceil\) levels of lookahead whenever that difference is nonnegative. The difference is 1 at \(d=6\), 5 at \(d=20\), and 26 at \(d=100\). At \(d=6\) the entire family of 26,384 even fits the 32,768 slots allocated to one child.

## 5. Preserve a decision problem through a commitment

The most useful extension exchanges a stronger hypothesis for a stronger conclusion. Let \(Y\ne\varnothing\) be a family outside \(D\). Assume for every \(T\subseteq D\), \(|T|\le q\), there is **one common** proper \(Z\subsetneq D\) containing \(T\) such that \(Z\cup y\in F\) for *all* \(y\in Y\). If \(M\) denotes optimal worst-case OR depth, then
\[
                    M(F)\ge q+M(Y).
\]

[Product.lean](../../../formal/testing-hhw-global-invariant/Product.lean) constructs an actual exterior strategy from any strategy for \(F\). Tests touching the interior can be forced positive for \(q\) rounds. Exterior tests keep their ordinary action on \(Y\). Once the budget is exhausted, freeze a common \(Z\) and simulate the remaining tree. Any tests made constant by \(Z\) are skipped. The word *common* matters. Choosing a different \(Z\) for every \(y\) can make interior tests reveal exterior information.

**A separating example.** Take three marked sites among six, required to hit a specified pair. There are 16 inputs. Each individual site occurs 10 or 7 times, and every pool of size at least two has at most four negative inputs. Thus no first test splits 8–8. Depth is exactly five by individual testing. Adjoin an independent pair with exactly one mark. [Carry.lean](../../../formal/testing-hhw-global-invariant/Carry.lean) proves the resulting 32 inputs require at least six tests. All one-shot fibre weights are at most 32 by exhaustive check. A separate question on the pair and five on the original sites suffice.

**An unbounded separation in lookahead, proved here on paper.** Adjoin \(m\) independent exactly-one pairs. Iterating the common-completion argument gives exact depth \(5+m\). Yet \(W=16\cdot 2^m\). To see why, first check the base 16 inputs directly. In a product with one extra pair, a core missing both sites simply doubles every old tagged weight. For a core containing both, \(q\ge2\) is impossible and a single commitment to one pair site leaves at most half the product. The same half bound applies at \(q=1\) if the core contains just one pair site. In this last configuration, for \(q>1\) commit to that site and \(q-1\) old positions. Tags containing the other site vanish. The remaining completions must still miss an old core position. Their weight is at most twice the previous \(W\). Thus the equality follows by induction.

A decision tree can query the added pairs first. Along every resulting branch only fixed labels are introduced, which cannot increase \(W\). A core containing a fixed absent label gives zero for positive \(q\). Fixed present labels may be removed from a core since commitments can be restricted to its variable sites. Therefore a universal-query proof with only \(W\) at its leaves cannot refute height \(4+m\) within \(m\) levels. The product rule pays all \(m\) at once, reusing the single exterior obstruction. pair_test.py enumerates all cores through three pairs and checks exact minimax through two. This family has extra promises. No embedding closing the unrestricted positive-triple case is claimed.

**Next mathematical test.** On a cycle with \(a\) core sites, suppose each row meets either zero or at least two core sites. Every choice of \(a-1\) core sites hits all touching rows. If \(Y\) is the entire residual family of exterior \((d-a+1)\)-sets hitting all disjoint rows, then \(M(F)\ge a-1+M(Y)\) provided \(Y\ne\varnothing\) and \(d\ge a-1\). The same argument works for any such set of columns. This is the [stopping-set condition from erasure decoding](https://arxiv.org/pdf/1102.3173#page=5). [Stopping.lean](../../../formal/testing-hhw-global-invariant/Stopping.lean) proves the strategy extraction for any such nonempty set, with the stated size and feasibility requirements. A useful next search is to maximize **the residual proved depth plus the forced charge** over these sets. The desired global theorem still needs a reason every hypothetical short tree encounters a sufficiently expensive state. Cycles observed in one successful proof graph do not imply this.

Stopping-set tests checked 10,741 eligible blocks across 1,677 six-site families, using the exact exterior minimax depth. The stopping-set rule beat counting in 22 families and beat the optimized single fibre bound in zero. Its separate advantage appears in the eight-site example and the repeated-pair family above. See stops.json.

## 6. Validation and optimization

Search uses explicit families, drops constant tests and tries a representative for every vector of query sizes inside identical history columns. Once one child is too large the split is already covered. Fast search uses bit sets, a necessary support test, compatible commitments, whole-core subtraction and intersection of exterior multiplicities. The average-support bound must skip only the current size when the interior can still grow. The early implementation stopped too soon. The final threshold oracle agreed with exhaustive weights on 4,460 budget checks across two overlapping six-site suites.

| Positive triple | Count only | Binary rank | Minimum cover | Whole active core | Exact, any core |
|---|---:|---:|---:|---:|---:|
| 11 sites, 3 marks, reject height 7 | 6 | 6 | 6 | 5 | 4 |
| 14 sites, 4 marks, reject height 10 | 9 | 9 | 9 | 8 | 7 |

Entries are first successful lookahead in the specified search. Failure at less lookahead is inconclusive for the mathematical problem. Six-site tests cover 1,677 labelled families with a positive triple and up to two additional positives, for \(d=2,\ldots,5\). Counting attained exact minimax depth on 1,453 and exact fibres on 1,536. The second suite has 2,158 families without a required triple, again with at most two positives. Some test families are denser than the target.

| 14-site case at each first successful horizon | Counting | Exact with pruning |
|---|---:|---:|
| Visited states | 4,231 | 1,350 |
| Exported nodes | 1,633 | 506 |
| After explicit permutation reuse | 110 | 79 |
| Median search time, seven runs | 263 ms | 166 ms |
| Median replay of folded proof, five runs | 95 ms | 79 ms |

Timings are warm local Python 3.14.3 measurements on arm64, with search stopping at the chosen horizon. The slow exhaustive exact evaluation took 7.70 s in its successful 14-site run. The 502 preselected cycle formulas took about 49 ms in Python, excluding discovery and proof production. The 11-site case visited 26 states versus 24 with counting. Smaller lookahead need not reduce search work.

Independent verifier checks all split orbits by testing the generating transpositions against the family, recomputes every commitment, and checks each reused child with an explicit bijection. Degree signatures guide the compressor only. Negative tests corrupt a cell partition, load, root or permutation. The finite graphs have Python replay. Lean verifies the underlying lemmas and specified examples.

## 7. Literature and what transferred

| Source | Technique and boundary of the comparison |
|---|---|
| [Fischer, Klasner and Wegener](https://doi.org/10.1016/S0166-218X(98)00119-X) and [Leu](https://doi.org/10.1017/S1446181108000175) | Work on exact cutoff and product subproblems. Leu's Corollary 3.7 already gives the exactly-one pair identity for the ordinary exterior problem. The reusable form here allows an arbitrary exterior family under the common-completion hypothesis. |
| [Chepoi on Johnson graphs](https://arxiv.org/abs/1503.04047) | Represent exchange as graph distance. Work in the ambient space of fixed-size sets. Feasible vertices need not contain a shortest path between the two chosen inputs. |
| [Minimal transversal enumeration](https://drops.dagstuhl.de/storage/00lipics/lipics-vol349-wads2025/LIPIcs.WADS.2025.15/LIPIcs.WADS.2025.15.pdf#page=5) | Private edges give an identity minor. The rank bound can be weak when several covers fit different commitments. |
| [Covering designs](https://ljcr.dmgordon.org/cover.html) | A tag's surviving patterns must cover every commitment, with multiplicity. Count incidences first and evaluate exact minima only on survivors. |
| [Berlekamp weights in search games](https://vadim.sdsu.edu/epy.pdf#page=5) and [binary minimax trees](https://arxiv.org/abs/0812.2868) | Use a capacity potential and a depth offset. Exterior splits conserve mass. Interior tests instead use a forced positive answer. Noise and free choice of binary questions are absent here. |
| [Dahiya and Mahajan](https://arxiv.org/abs/2209.12877) | Use adversarial choices to certify a path. Their decision-tree rank and our incidence-matrix rank are different quantities. |
| [MurTree](https://www.jmlr.org/papers/v23/20-520.html) | Cache a remaining subproblem and prune by a certified lower bound. Here equivalent children are checked by a permutation and the objective is exact worst-case identification. |
| [Hypergraph group testing](https://arxiv.org/abs/2412.17751) | Put a general family of possible marked sets at each vertex. Any distribution-dependent performance guarantee needs a separate argument for worst case. |
| [Earlier exchange argument](../../../formal/testing-hhw-global-invariant/Exchange.lean), [finite search 277](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/277), [exceptional paths 365](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/365) | Keep rank and distance on the same retained path. The cited discussion notes are leads. No public computation or conjectural path constraint is a premise of the local Lean proofs. |

## 8. Replay

From this directory run `python3 -Bu replay.py --ablation --lean`. Generated logs stay local. Expected output hashes pin their exact contents. The default run checks the manifest and replays the numerical artifacts from clean copies. The optional flags repeat the lookahead sweep and the Lean build. Use `python3 -B bench.py` for new timings in a separate copy. Python 3.10 or later suffices for the standard-library scripts. The Lean audit additionally requires the suite verifier at H1_ROOT, LEAN_BIN pointing at Lean 4.33.1 and LEAN_PACKAGES pointing at the built dependencies, including mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. audit.py supplies local defaults and checks hashes and permitted axioms. The source tree includes the three historical input JSON files and earlier graph selections. No credentials or network are needed for the numerical replay.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
