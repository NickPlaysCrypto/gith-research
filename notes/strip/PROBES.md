# Finding a hidden attachment from boundary parity

Research note · 12 December 2026 · nickplayscrypto, Independent Researcher

**Status.** Mathematical argument and exhaustive finite tests. This extension is outside the Lean bundle. Priority and independent human review remain open.

## What changes when we ask an inverse question?

The strip construction counted matchings on a known graph. Here the graph contains an unknown local modification and we want to reconstruct it. A boundary experiment returns a single bit, the parity of the weighted matching count of the whole modified strip.

At width four the row bits `0101` distinguish all 256 possibilities with eight queries. Four carefully chosen extra queries permit correction of any single wrong answer. The control `0011` gives just 121 distinct eight-bit readings in the same protocol. The leading $16\times16$ binary Hankel matrices for both clean strips have rank 16. High recurrence order alone does not guarantee identification.

## Protocol and theorem

Let $w\ge1$, $D=2^w$ and $M=D+1$. Let $B$ be a symmetric $w\times w$ binary matrix. The ordinary column graph uses its off-diagonal entries for unit edges. The diagonal bits encode monomer weights 1 at a one and 2 at a zero. Corresponding sites across adjacent columns have unit edges. Define
$$
F_0=0,\quad F_1=I,\quad F_{j+1}=BF_j+F_{j-1}.
$$
Assume $F_{2M}=0$ and $F_j$ invertible for $1\le j<M$. These are sufficient algebraic conditions. The maximal-index irreducible path designs in designs.json satisfy them. Indeed their characteristic polynomial divides the scalar Fibonacci polynomial at $M$ and is coprime to every earlier positive one. Cayley–Hamilton, Bézout and $F_{2M}=BF_M^2$ give the conditions.

Hide one extra vertex of monomer weight one in an $M$-column core. It has unit edges to an unknown **nonempty** subset $q$ of the $w$ rows of a single unknown column $s\in\{1,\ldots,M\}$. Also allow the state with no extra vertex. An isolated extra vertex has no effect and counts as this absent state.

1. Place $r$ ordinary columns before the core and $M-1-r$ after it, for a total of $2M-1$ columns. The leftmost column is always clean. Use $r=1,2$.
2. For each row $i$, start fresh and swap monomer weights 1 and 2 in every row of the first column **except** $i$. Record the matching parity. Within each group list the responses in increasing row order.

**Claim.** These $2w$ nonadaptive queries always recover the absence state or both $s$ and $q$. They attain the counting lower bound since
$$
1+M(2^w-1)=2^{2w}.
$$
Each answer is a global count modulo two. The query budget excludes the work of computing a parity, changing boundary conditions, and decoding. The padding is part of the oracle model.

## Why it works

**Step 1.** Over the binary field take the adjacency matrix with diagonal monomer parities. Its determinant equals the matching parity. Permutations that are not involutions cancel with their inverses, and the surviving fixed points and transpositions give monomers and dimers. The extra vertex gives a last diagonal entry 1. Eliminating it adds $v v^\top$ to the ordinary matrix, with $v$ the vector $q$ supported in column $s+r$. The boundary flips each add $e e^\top$ for a first-column coordinate vector.

**Step 2.** The clean matrix $A$ on the padded strip has a $w$-dimensional kernel with basis matrix $U$ whose block at column $j$ is $F_j$. The zero left endpoint and free first slice determine the entire solution. The zero right endpoint holds by $F_{2M}=0$. For a matrix $V$ with $w$ update columns,
$$
\det(A+VV^\top)=1\quad\Longleftrightarrow\quad U^\top V\text{ is invertible}.
$$
Indeed if $V^\top U$ has a nonzero kernel vector $a$, then $Ua$ survives. Conversely applying $U^\top$ to $(A+VV^\top)x=0$ gives $V^\top x=0$ under invertibility. Hence $x=Ua$ and then $a=0$. This uses symmetry of $A$ and works even when its kernel intersects its image.

**Step 3.** The first $w-1$ columns of $U^\top V$ are the standard basis except for $i$. The final column is $F_{s+r}q$ since $B$ is symmetric. The parity is exactly coordinate $i$ of that vector. With no marker there are fewer than $w$ updates, giving zero for every query. In particular, the clean strip is insensitive in parity to any fewer than $w$ independent rank-one changes, yet $w-1$ controlled changes expose the unknown one.

**Step 4.** Write $C(x,y)=(y,x+By)$. This transformation has inverse $(x,y)\mapsto(y+Bx,x)$. The observed pair is
$$
(F_{s+1}q,F_{s+2}q)=C^{s+1}(0,q).
$$
An equality for two locations $s<t$ would imply $(0,q)=C^{t-s}(0,q')$, impossible because $F_{t-s}$ is invertible and $q'$ is nonzero. At one location $C$ is invertible, and the all-zero answer uniquely signals absence. A decoder can step backwards for $s+1=2,\ldots,M+1$ and look for a zero first component, reading the second as the mask. This uses two width-$w$ vectors and up to $M+1$ inverse steps. Thus uniqueness requires no exponential lookup table.

For each possible column the response pairs form a $w$-dimensional subspace. They partition the nonzero binary $2w$-vectors. This is a spread, a known construction in [finite-geometry coding](https://arxiv.org/abs/0805.0507). The Fibonacci matrices are related to [cyclic mutually unbiased bases](https://arxiv.org/abs/1104.0202). The research question here is the realization by matching counts with such restricted boundary access. No novelty claim is made for the spread or the error-correcting code.

## Width four with one corrupted answer

Use `0101` in row order, giving weights $(2,1,2,1)$. An experiment uses a 17-column core within 33 columns. Keep the eight primary queries and add these four, with $i$ the 1-based unchanged boundary row.

| Left padding $r$ | Row $i$ | XOR mask over the first eight answers, first answer at left |
|---:|---:|:---|
| 4 | 3 | `01011111` |
| 4 | 4 | `00110111` |
| 5 | 2 | `10111100` |
| 5 | 3 | `11111001` |

Perform each extra experiment on the original hidden configuration. Computing checks from already noisy answers would add no information. The masks come from the same binary recursion across padding lengths. Let $P$ have the four masks as rows. The twelve columns of $[P\mid I_4]$ are nonzero and distinct, so the syndrome determines any single bad bit. For example, column 7 and rows 1 and 4 give `1010 1010 0011`. An error on bit 3 gives `1000 1010 0011` and syndrome `0111`, the third column. Two wrong answers can mislead this decoder.

Twelve queries are optimal for one adversarial answer flip. With eleven binary responses the 256 disjoint radius-one balls would need $256\cdot12>2^{11}$ strings. With twelve, probes.py verifies all $256\cdot13=3328$ clean and single-error cases. For a deterministic adaptive procedure of fixed depth the same bound follows because each choice of the single lie position or no lie produces a distinct transcript for a given state.

## Evidence and next tests

- Widths 1–5 passed exhaustive direct matching-count checks on all positions and masks, including absence.
- Widths 6–8 passed exhaustive algebraic injectivity checks. The original 18 row certificates were rechecked separately.
- The integer counts confirm the four extra probes and the rank-16 control comparison. The 121 readings for `0011` concern this specific protocol. They do not rule out other ways to probe that pattern.

A natural next question is which widths attain the one-error sphere bound using only the simple first-column changes and ordinary padding. The code also supplies an exact benchmark for algorithms that reconstruct graphs from boundary data. Physical use would require a way to measure the parity of a whole partition sum reliably. Ordinary approximate counts do not generally provide that bit.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
