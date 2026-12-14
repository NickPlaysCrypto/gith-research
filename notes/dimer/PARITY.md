# Superpolynomial recurrence order for domino tilings of two-layer strips

**Lean proof of Theorem 1 · review addendum · 12 December 2026**

nickplayscrypto, Independent Researcher

For every real polynomial $P$, there is a single $K$ such that for all $k\ge K$ and all positive odd integers $p,q$,

$$
r_{3^k-1}(p/q) > P(3^k-1).
$$

In particular the result holds at activity one. The threshold is uniform in the activity, even if the ratio changes with the width. The proof uses boundary operators on the full strip. The manuscript gives a different argument through a folded transfer.

## Statement and scope

[DimerStrip.lean](../../formal/dimer-width/DimerStrip.lean) counts layouts on two labelled open rectangles of width $w$ and length $n$. Both layers have the same vacant sites. Each such site contributes weight $a$ and can be viewed as a domino joining the layers. All in-layer dimers have weight one. The empty rectangle has weight one. The formal definition uses a direct sum over layouts with a site-by-site covering condition.

Write $Z_n$ for this sum. The order $r_w(a)$ is the least natural number $r$ for which there exist real constants $c_i$ and a delay $N$ with

$$
Z_{n+r}=\sum_{i=0}^{r-1}c_i Z_{n+i}\qquad(n\ge N).
$$

The coefficients and delay can change with the width. [DimerParity.lean](../../formal/dimer-width/DimerParity.lean) proves the following statements in the namespace `DimerStrip`.

| Declaration | Conclusion |
|---|---|
| `least_order`, `order_attained` | For every $a>0$, the real dimension of the span of the boundary vectors equals the least eventual order. A recurrence attaining this order starts at length zero. |
| `manuscript` | For $k\ge 1$ and odd $p,q$, the minimum satisfies the two inequalities in Theorem 1 below. |
| `odd_ratio_bound` | The product bound applies whenever $3^k$ divides $w+1$. This declaration uses $k-1$ as its argument. |
| `eventual_minimum`, `unit_minimum` | The uniform polynomial statement above and its specialization at one. |
| `beyond_polynomial` | Beyond any requested width there is a width where **every** permissible recurrence beats the given polynomial. |

$$
r_{3^k-1}(p/q)\ \ge\ 2\prod_{i=1}^{k-1}(2\cdot3^i+1)\ \ge\ 2^k3^{k(k-1)/2}.
$$

For example the product bounds at widths 2, 8, 26 and 80 are 2, 14, 266 and 14,630. These are lower bounds. The proof leaves exponential growth at one, the manuscript's separate projected-rank formula (Theorem 5), and nonlinear algorithms open to further analysis. It uses no conjectural number-theoretic hypothesis or generic-weight exception set. Human review of the model correspondence and priority remains pending.

## Proof map

1. **From layouts to rank.** In [DimerStrip](../../formal/dimer-width/DimerStrip.lean), `partition_eq` identifies the sum with the transfer from the empty boundary. Symmetry gives a Gram identity. A scalar recurrence makes the corresponding vector difference orthogonal to itself. Injectivity removes the delay. In [Lift](../../formal/dimer-width/DimerParity/Lift.lean), `rank_le` bounds the dimension of the orbit. Conversely, the first linear dependence gives a scalar recurrence by pairing with every prefix. See `exists_order_le` in the root file.

2. **Column operators.** Work over the algebraic closure of $\mathbb F_2$. In [Operators](../../formal/dimer-width/DimerParity/Operators.lean) let $X_i$ insert site $i$, $D_i$ remove it, and $J$ complement a mask. A forbidden insertion or removal gives zero. [Gates](../../formal/dimer-width/DimerParity/Gates.lean) and [Column](../../formal/dimer-width/DimerParity/Column.lean) show that $T=J\prod_{ij}(1+X_iX_j)$ counts exactly the legal column fillings modulo two. The factors are involutions. For column adjacency $A$, the identities are $D(u)T=TX(u)$ and $X(u)T=T(D(u)+X(Au))$.

3. **Independence.** For $Au=tu$ and $b+b^{-1}=t$, the operator $B=X(u)+b^{-1}D(u)$ satisfies $BT=bTB$. [Modes](../../formal/dimer-width/DimerParity/Modes.lean) uses the two identical colour components to cancel pairings in characteristic two. A separating functional proves that all choices of reciprocal roots produce the same nonzero vector from the empty boundary. With $m$ distinct products of roots, the zero mode separates the even and odd lengths. Two Vandermonde systems on the squared products then force $2m$ independent columns in [Rank](../../formal/dimer-width/DimerParity/Rank.lean).

4. **Available roots.** In [Waves](../../formal/dimer-width/DimerParity/Waves.lean), a nontrivial $(w+1)$st root $z$ gives a profile $z^j+z^{-j}$ with zero endpoints and eigenvalue $t=1+z+z^{-1}$. Order three gives the zero mode. Write $F_j(x)=x^{2^j}$. At level $i\ge1$, set $d=3^i$ and $e=d/3$. A primitive root of order $3d$ gives $t$ of Frobenius period $d$. In [Frobenius](../../formal/dimer-width/DimerParity/Frobenius.lean) and [Splitting](../../formal/dimer-width/DimerParity/Splitting.lean), the three conjugates of $1/t$ under $F_e$ sum to zero by a cubic identity. Thus a solution of $y^2+y=1/t$ is fixed by $F_d$, and $b=(y+1)/y$ supplies a reciprocal root fixed by $F_d$.

5. **Counting without collisions.** The product of the $d$ conjugates of $b$ is one. Flipping one choice to its inverse, starting with either uniform choice, gives $F_j(b^2)$ and their inverses. Together with one these give $2d+1$ choices. The map $x\mapsto F_e(x)/x$ cancels all previous factors. [Separation](../../formal/dimer-width/DimerParity/Separation.lean) proves that the new ratios retain full period and separate the choices. [Products](../../formal/dimer-width/DimerParity/Products.lean) multiplies the counts over the levels.

6. **Return to the reals.** In [Lift](../../formal/dimer-width/DimerParity/Lift.lean), scale each length-$n$ vector by $q^{wn}$ to obtain an integer column. Oddness of $p,q$ makes its reduction the unweighted column. Lift a left inverse modulo two to an integer matrix. The determinant of the resulting square product is odd, so independence holds over the reals. Only integer columns are reduced modulo two. Real recurrence coefficients remain unrestricted.

## Reproduce the proof

Use the pinned Lean 4.33.1 toolchain with Elan and Lake. From a fresh extraction check `SHA256SUMS` with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. With no local dependency cache, run `lake exe cache get` first. This requires network access to the pinned dependencies.


[ParityCheck.lean](../../formal/dimer-width/ParityCheck.lean) prints the model, theorem types and axiom dependencies, then checks a separate restatement using the original recurrence equation and one-based product. Expect only `propext`, `Classical.choice` and `Quot.sound`. The single worker limits memory during replay. Lean's bundled checker replays the project declarations relative to the imported libraries. No second proof assistant is involved.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
