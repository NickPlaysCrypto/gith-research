# When every boundary state is necessary

**Research note · 12 December 2026 · nickplayscrypto, Independent Researcher**

**Status.** Lean verification covers the all-width matching and gas results and the patterned bilayer lower bound. The general classification and quantum discussion remain outside the formalization. Independent human review and priority assessment remain open. The earlier [Lean result](../dimer/PARITY.md) is about a different model.

## Main result

For every width $w\ge1$ one can label the rows of a rectangular grid with the two numbers **1 and 2** so that the monomer–dimer partition function has **least eventual linear recurrence order exactly $2^w$** in the length. A monomer has its row's weight and a dimer has weight one. All four sides are open. The same construction gives exact order $2^w$ in a family of strictly positive interacting lattice gases, and order **at least** $2^w$ in a family of bilayer perfect-matching models. The labels can be fixed independently of the length. The interacting gas also attains the maximum outside a finite exceptional set of real interaction strengths at each width (§6).

An order $r$ means that some real $c_j$, constant in length, and some $N$ satisfy

$$
Z_{n+r}=\sum_{j=0}^{r-1}c_j Z_{n+j}\qquad(n\ge N).
$$

A transfer with $w$ binary edges across its cut gives $D=2^w$ as an upper bound for the single layer. The construction forces equality even if the recurrence can ignore an arbitrary prefix. Thus every exact representation $u^\top T^n v$ on a tail needs at least $D$ dimensions. This concerns exact, fixed linear representations of a single sequence. Approximation, nonlinear methods and runtimes in general are separate questions.

**Example.** At width four use the word `0101`. Bit 0 means weight 2 and bit 1 means weight 1, so the row weights are $(2,1,2,1)$. For lengths starting at zero the sums start $1,11,305$. In every cycle of 17 lengths the only even value occurs at $n\equiv16\pmod{17}$. This forces order 16. Eighteen explicit designs include a width-64 instance of order $18\,446\,744\,073\,709\,551\,616$. It is certified by computations on polynomials of degree 64 and binary matrices of size 128.

## 1. A small binary matrix determines the parity sequence

Let $G$ be any simple graph on $w$ vertices. Stack $n$ copies with a unit edge between each vertex and its copy in the next slice. Sum over **all** matchings, with a factor $a_i$ for each uncovered vertex at position $i$. The empty stack has value 1. Initially take positive integer $a_i$. Write $b_i=a_i\bmod 2$ and work over $\mathbb F_2$ with

$$
 B=A(G)+\operatorname{diag}(b),\qquad
 F_0=0,\quad F_1=1,\quad F_{j+1}=xF_j+F_{j-1}.
$$

**Lemma 1.** $Z_n\bmod 2=\det F_{n+1}(B)$.

**Proof.** Form the block tridiagonal matrix with diagonal blocks $B$ and both neighboring blocks $I$. In its determinant expansion, reverse the cycle of length at least three containing the least vertex among all such cycles. This pairs terms of equal weight. Fixed points contribute $b_i$ and transpositions contribute unit edges. The surviving sum is precisely the weighted matching count modulo two.

For a kernel vector with slices $v_j$, impose $v_0=v_{n+1}=0$. The equations force $v_j=F_j(B)v_1$. Thus the block matrix is invertible exactly when $F_{n+1}(B)$ is invertible. Binary determinants are zero or one. Length zero holds separately. No diagonalizability is needed. $\square$

In particular a binary linear system on a repeated graph is uniquely solvable for every right hand side exactly when the weighted sum is odd. This is the same kernel test that arises in variants of Lights Out where the self-toggle is specified by the row.

## 2. A single missing residue forces maximal real order

**Lemma 2.** Suppose $B$ has irreducible characteristic polynomial $p$ of degree $w$, and the least positive $j$ with $p\mid F_j$ is $M=D+1$. Then

$$
 Z_n\bmod 2 = \mathbf 1_{M\nmid n+1}.
$$

Indeed for a root $t\ne0$ of $p$, choose $y+y^{-1}=t$. The two solutions are distinct and

$$
 F_j(t)=(y^j+y^{-j})/t.
$$

The order of $y$ is odd, so $F_j(t)=0$ exactly for multiples of that order. All conjugates of $t$ give the same test. The excluded root $t=0$ would have index 2. For the nonzero root the first zero occurs exactly at its index, as claimed.

**Lemma 3.** Any sequence integral at 2 with the displayed parity has eventual real recurrence order at least $D$. Here integral at 2 means a rational with odd denominator, reduced modulo two by inverting that denominator.

**Proof.** Start a $D$ by $D$ Hankel matrix $H_{ij}=Z_{L+i+j}$, $0\le i,j<D$, at any multiple $L$ of $M$. Its binary matrix is all ones except where $i+j=D$. Subtract row zero from every other row. Rows 1 through $D-1$ become different unit vectors in columns 1 through $D-1$. Row zero has first entry one. Hence $\det H$ is nonzero modulo two and over the reals. Multiples $L$ occur arbitrarily far along the sequence. An order $r<D$ relation on a tail would make column $r$ a combination of its predecessors. This argument never reduces real recurrence coefficients modulo two. $\square$

For the matching model the incoming and outgoing edge subsets index a $D$ by $D$ transfer. Each entry sums the internal matches and residual monomer weights after reserving those two subsets, with zero for overlapping subsets. Empty boundary vectors give the required sum. Cayley–Hamilton supplies the opposite inequality. This proves exact order under Lemma 2's hypothesis. Equivalently the reduced ordinary generating function has denominator degree $D$.

## 3. Existence at every width with a nearest-neighbor path

Choose $y$ of order $M=2^w+1$ in $\mathbb F_{2^{2w}}^\times$, possible by cyclicity. Then $y^{2^w}=y^{-1}$ and $t=y+y^{-1}$ is nonzero in $\mathbb F_{2^w}$. If $t^{2^j}=t$ for $0<j<w$, the two roots of $Y^2+tY+1$ would imply $2^j\equiv\pm1\pmod M$, impossible by size. Its minimal polynomial is therefore irreducible of degree $w$ and has Fibonacci index $M$.

Use the **binary tridiagonal realization theorem** of Mesirov and Sweet, as stated explicitly by [Spengler and Kraus around equations (56)–(57)](https://arxiv.org/pdf/1309.6557#page=12). Every irreducible binary polynomial of degree $w$ occurs as the characteristic polynomial of a tridiagonal matrix with ones on both adjacent diagonals and a binary main diagonal. This gives exactly $B=A(P_w)+\operatorname{diag}(b)$. For $w=1$ use $b_1=1$. The external theorem supplies existence in this argument. The [Lean construction](../../formal/parity-strips/ParityStrips/Design.lean) proves the needed existence internally by a binary linear functional and a three-term recurrence. Each individual design is checkable without invoking that theorem.

There are $\varphi(M)/(2w)$ such polynomials since generators are paired by inversion and their traces have Frobenius orbits of size $w$. At $w>1$ each has two reversed binary path realizations by [Cattell, Corollary 6.13](https://dspace.library.uvic.ca/bitstream/handle/1828/9439/Cattell_KevinMichael_PhD_1995.pdf#page=125). Thus $\varphi(M)/w$ ordered row words have this maximal-index irreducible certificate. The construction permits *every* positive odd-denominator monomer activity of the specified parity and unit dimers. The parity argument also permits restarting with any local transfer whose entries have the same reductions.

## 4. Classification for arbitrary repeated graphs

There is a stronger test than the single missing residue. Factor $\chi_B$ over $\mathbb F_2$. For each **distinct** irreducible factor $f\ne x$, put $d_f=\deg f$ and $m_f=\min\{j>0:f\mid F_j\}$. Let $\epsilon=1$ if $x\mid\chi_B$, otherwise 0. The quadratic-root argument shows $m_f$ is odd and divides $2^{d_f}-1$ or $2^{d_f}+1$, since $2^{d_f}$-power Frobenius fixes the two roots or interchanges them. The zero root has the alternating sequence $F_j(0)=j\bmod2$.

**Theorem.** The binary scalar order of $Z_n$ equals $2^w$ if and only if all three conditions hold.

1. $\chi_B$ is squarefree.
2. Every nonzero factor has $m_f=2^{d_f}+1$.
3. These odd indices are pairwise coprime.

In particular these conditions suffice for maximal **real** order. Failure of the parity test is inconclusive over the reals.

**Proof.** Let $s=n+1$. Lemma 1 says that each factor contributes the function $h_m(s)=\mathbf1_{m\nmid s}$, with $m=2$ for the zero root. Multiply these functions pointwise. Repetitions do nothing. Triangularization over a splitting field justifies this rule even for nondiagonalizable $B$.

For odd $m$, the function $\mathbf1_{m\mid s}$ equals $\sum_{\xi^m=1}\xi^s$ in characteristic two. Hence $h_m$ has precisely the $m-1$ nonidentity frequencies, each with coefficient one. Distinct nonzero frequencies are independent by Vandermonde, with the same rank on every tail. The dimension of the span of shifts equals the minimum recurrence order, since the first dependence propagates. Extending the coefficient field preserves rank. These periodic sequences have finite cyclic Hankel matrices containing every shift.

The odd product has order at most $\prod_f(m_f-1)$ over the nonzero factors. It attains that product if the indices are pairwise coprime, since multiplication of the frequency choices is then injective. If two share a nontrivial divisor, choose a nonidentity root $\xi$ of that common odd order. The distinct tuples $(\xi,\xi^{-1})$ and $(\xi^{-1},\xi)$ collide even with all other coordinates fixed. Thus the support is strictly smaller. The indicator for $m=2$ doubles the order when present. Indeed the cyclic shifts of the pointwise product run through all pairs of shifts by the Chinese remainder theorem for 2 and the odd period. In these coordinates their span is the tensor product, and the two shifts of the alternating indicator have rank two.

Consequently the order is bounded by $2^\epsilon\prod_{f\ne x}(m_f-1)\le2^{\epsilon+\sum_{f\ne x}d_f}\le 2^w$, and equality requires and suffices for the three conditions. $\square$

**Exact formula below the maximum.** For each subset $S$ of the nonzero factors let $\ell_S=\operatorname{lcm}_{f\in S}m_f$ and set $\ell_\varnothing=1$. Put $L=\ell_{\rm all}$. Then the binary order is

$$
 2^\epsilon\sum_{d\mid L}\varphi(d)
 \left(\#\{S:d\mid\ell_S\}\bmod2\right).
$$

Expand $\prod_f(1+\mathbf1_{m_f\mid s})$. A term indexed by $S$ contributes all characters whose orders divide $\ell_S$, so even multiplicities cancel. This formula handles empty products and repeated indices. Factoring and enumerating divisors can still be expensive.

**A separating example.** Word `0011` has $\chi_B=x(x+1)(x^2+x+1)$, with indices $2,3,5$. It saturates the rank $2\cdot2\cdot4=16$ although it lacks the irreducible index-17 certificate. This distinguishes full rank from the quantum cycle below.

## 5. Applications of the same certificate

### Hard-core and interacting lattice gases

Attach one pendant vertex to every weight-2 site in the path strip. Call the unweighted graph $H_n$. An uncovered base vertex has two choices if a leaf is attached, and one otherwise. Thus the number of matchings of $H_n$ equals the weighted monomer–dimer sum. Matchings are independent sets on the line graph $L(H_n)$, whose sites represent edges of $H_n$.

Now occupy any subset $S$ of these sites, let $c(S)$ count occupied adjacent pairs and define

$$
  Y_n(\eta)=\sum_{S\subseteq E(H_n)}\eta^{c(S)}.
$$

**Corollary.** For every nonnegative rational $\eta$ with even numerator and odd denominator, in lowest terms, $Y_n$ has least eventual real order exactly $2^w$ for the designed rows. This includes hard exclusion at zero (use $0^0=1$), a strictly positive repulsion at $2/3$ and a strictly positive attraction at 2.

Modulo two only independent sets survive. For the matching upper bound on dimension, place a binary variable on each edge of $H_n$. Each vertex with $k$ occupied incident edges contributes $\eta^{\binom{k}{2}}$ since every adjacent pair shares one endpoint. Sum inside each column, keeping just the $w$ incoming and $w$ outgoing edge bits. This is a fixed $D$ by $D$ transfer with empty external seams. The pendant vertices add no seam bits. Lemma 3, or the full parity criterion in §4, gives equality. In Ising variables $\sigma_e=2\mathbf1_{e\in S}-1$ for $\eta>0$, the pair coupling is $\log(\eta)/4$ and the field at site $e$ is $\deg_{L(H_n)}(e)\log(\eta)/4$, up to an overall normalization. These are special fields and decorated graphs.

### A bilayer consequence at unit edge weights

Take two copies of the open grid and join corresponding sites by a rung only on rows where $b_i=1$. In a perfect matching fixed by layer exchange, the planar edges coincide and every remaining vertex must use its rung. Other matchings cancel in pairs modulo two. Therefore the parity equals the single-layer matching parity with monomers permitted exactly on the marked rows. The real perfect-matching sequence needs order **at least $2^w$**. All present edges have weight one. At least one row joins the layers, since an all-zero diagonal on a path has a zero root or repeated roots in characteristic two. The same lower bound follows if every rung is retained and each unmarked rung has weight 2, since parity is unchanged. This changes the model of the uniform-bilayer question, where every rung is present at the same weight. That exponential bound remains unresolved.

### A measurement circuit and its precise relationship to parity

On $w$ qubits let $U=D_B H^{\otimes w}$, where $D_B$ applies a controlled-Z gate along every edge of $G$ and a phase gate $\operatorname{diag}(1,i)$ at each marked vertex. The path uses only nearest-neighbor two-qubit gates. Up to Pauli phases, conjugation on binary $(X,Z)$ labels is
$$
 C=\begin{pmatrix}0&I\\I&B\end{pmatrix}.
$$
The computational basis has label subspace $(0,v)$. After $j$ steps its $X$ component is $F_j(B)v$. The two stabilizer bases are mutually unbiased exactly when the subspaces intersect trivially. Indeed their traceless diagonal operator spaces are spanned by their respective nonidentity stabilizer Paulis. Orthogonality of these spaces is equivalent to all squared basis overlaps being $1/D$.

**Thus $Z_n$ odd is equivalent to the computational basis and its image under $U^{n+1}$ being mutually unbiased.** This holds for any binary symmetric $B$. For the irreducible designs the bases at times $0,\ldots,D$ form a complete set because all nonzero differences through $D$ pass this test. Also $C^M=I$ by the Fibonacci recurrence and the two roots at every eigenvalue. Consequently $U^M$ acts as a Pauli up to phase. That Pauli commutes projectively with $U$ and its binary label is fixed by $C$. There is no nonzero fixed label because $B$ is invertible. Thus $U^M$ is scalar. Equivalently, disjointness through $D$ ensures maximal real order by the single-pulse argument. The converse from maximal rank alone fails as in §4.

The quantum construction builds on [Seyfarth and Ranade, §§2.1–2.2](https://arxiv.org/pdf/1104.0202#page=3) and [Spengler and Kraus](https://arxiv.org/pdf/1309.6557#page=12). The proposed contribution here is the direct scalar counting criterion and its consequences for exact classical transfers. Repeating a short circuit exponentially many times still takes exponentially many steps.

## 6. How far the result extends

For a fixed certified word, the gas has full order also for **all but finitely many real couplings**. The transfer entries are integer polynomials in $\eta$. At zero the transfer is the symmetric disjoint-seam matching transfer. After complementing the column labels and ordering by inclusion this matrix is triangular with unit diagonal, since at complementary seams the only choice is the empty internal edge set. Thus $\det T(0)=\pm1$. The initial $D$ by $D$ Hankel determinant is odd at zero. Away from the finitely many roots of the product of those two determinant polynomials, write the Hankel block at delay $L$ as $O T^L R$, where $O$ has rows $e^\top T^i$ and $R$ has columns $T^j e$ with $0\le i,j<D$. Every such block is invertible. In particular every transcendental positive coupling works for the whole family. At $\eta=1$ the gas simply counts arbitrary edge subsets and has eventual order one. This is a useful negative control.

## 7. What was tested and what could be new

design.py implements row synthesis by a deterministic search for an irreducible continuant with the desired index. It uses the path recurrence $p_{j+1}=(x+b_{j+1})p_j+p_{j-1}$ and checks $F_M=0\bmod p$ and $F_{M/r}\ne0\bmod p$ for every prime $r\mid M$. Under irreducibility, the root formula in §2 proves the index is exactly $M$. Trial division is intended for the supplied examples. Neither factoring $M$ nor this search comes with a general polynomial-time guarantee.

verify.py compares direct mask enumeration with the rank formula on all 1,098 symmetric binary matrices of sizes 1–4 and all 510 words of lengths 1–8. It separately checks powers of the binary block matrix on all 18 examples, including width 64. For one design at each width 1–5 it checks full bilayer matchings modulo two, exact gas transfers at $0,2,2/3$ and exact Gaussian-integer Clifford powers. See run record. The gas calculation at $2/3$ clears an odd denominator at every step. The arithmetic checks are independent of the original Lean development.


**Prior art and limits.** A targeted search covered rectangular monomer–dimer recurrences, matching parity and Lights Out, Fibonacci indices, binary hybrid cellular automata, and cyclic mutually unbiased bases. [Anzalone et al.](https://arxiv.org/pdf/math/0304359#page=8) study recurrence and reciprocity on products with paths. [Kong, Theorem 1](https://arxiv.org/pdf/2405.09457#page=3) fixes the number of polymers. [Cattell and Muzio](https://doi.org/10.1109/43.489103) give binary cellular automaton synthesis. The index construction and the tridiagonal connection to quantum bases are known. The determinant and transfer ideas also have precedents, including the earlier review.

I did not locate the exact parity-order classification or the resulting full scalar order theorem for these interacting gases in that search. They are the priority questions for a specialist. The application to decorated gases, whose interaction strength can vary with a fixed geometry, is a stronger publication target than the existence of cyclic bases. No general claim about the computational hardness of tensor networks or a quantum speedup follows.

**Next decisive tests.** Have an independent reviewer check the rank formula, the odd-denominator lift and the distinction between the two bilayers. The remaining Lean targets include the arbitrary-graph determinant identity, the classification and a certificate for the specific width-64 word. A separate high-risk question is quantitative approximate rank after physically meaningful normalization. An odd determinant alone gives no useful numerical conditioning guarantee.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
