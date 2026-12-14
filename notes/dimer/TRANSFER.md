# How recurrence order controls growth

For every real activity $a>0$, width $w\ge4$ and $j\ge0$, the open bilayer strip satisfies

$$
 0 < Z_{2j}, \qquad
 \frac{Z_{2j+2}}{Z_{2j}} < \frac{Z_{2j+4}}{Z_{2j+2}}.
$$

[Lean statement](../../formal/dimer-width/DimerTransfer/Rank.lean#L90) · checked paths · [conditional cubic theorem](../../formal/dimer-width/DimerTransfer.lean#L71) · submitted computation

Here $Z$ is the [original combinatorial partition sum](../../formal/dimer-width/DimerStrip.lean#L378). The result applies at **every shift**, including after an arbitrarily long transient. As a numerical illustration, at width four and unit activity the first three ratios are $121$, $32000/121$ and $9049169/32000$. Both mask propagation and direct vertex deletion on the open $2\times4\times n$ box gave these counts locally. The Lean proof uses no sampled counts.

## The shared argument

Let $u_j=K^j v$ and $s_j=v^\top K^j v$ for a finite real symmetric transfer matrix and any real boundary vector. Symmetry gives $u_i^\top u_j=s_{i+j}$. Both applications use the same identity

$$
 \|u_{j+2}-t u_j\|^2
 =s_{2j+4}-2t s_{2j+2}+t^2s_{2j}.
$$

* **When the square vanishes**, pairing the zero vector with all later vectors gives $s_{n+2}=t s_n$ for all $n\ge2j$. [residual_iff](../../formal/dimer-width/DimerTransfer/Rank.lean#L31) proves both directions for every order and coefficient vector. At $t=s_{2j+2}/s_{2j}$ equality of successive ratios would force order at most two. [width_bound](../../formal/dimer-width/DimerStrip.lean#L480) rules that out. The same reasoning with the [fixed odd-ratio theorem](../../formal/dimer-width/DimerParity.lean) makes every monic residual below its superpolynomial order bound strictly positive at every shift.
* **When the square is nonnegative**, any $t\ge0$ with $t s_{2j}\le s_{2j+2}$ propagates forward. For $s_{2j}>0$, Cauchy–Schwarz on the rows of $K^n$ gives $t^n\le\operatorname{tr}(K^{2n})$. This is [cut](../../formal/dimer-width/DimerTransfer/Core.lean#L118). It allows signed boundary vectors and singular matrices. The [strip](../../formal/dimer-width/DimerTransfer/Rank.lean#L110) and the [two cubic cuts](../../formal/dimer-width/DimerTransfer/Lattice.lean#L103) instantiate this same theorem.

The arrows below summarize the proof dependencies. TransferShape.lean checks selected direct references in compiled proof terms. The shared estimate gives a strict improvement for strips but supplies no quantitative size for the improvement on another lattice.

```mermaid
flowchart TD
    G["Squared residual identity"] --> E["Zero implies eventual recurrence"]
    W["Strip width bound"] --> S["Strict strip ratios"]
    E --> S
    G --> P["Propagate a lower ratio"]
    P --> C["cut · lower bound on periodic trace"]
    S --> T["Improving strip trace bounds"]
    C --> T
    C --> F["First and second cubic cuts"]
    C --> R["Reflected trial bound"]
    F --> B["Finite cubic inequality"]
    R --> B
    U["Upper comparisons and cover inequality"] --> B
    A["Geometry and witness hypotheses"] -.-> B
    B --> L["Conditional entropy bound"]
    H["Given thermodynamic limit"] -.-> L
```

## Cubic proof boundary

The [model](../../formal/dimer-width/DimerTransfer/Lattice.lean) sums closed sequences of inter-plane masks and in-plane involutions. The torus size is $L=2^{m+5}$. The [surface](../../formal/dimer-width/DimerTransfer/Surface.lean) uses signed groups with the same explicit vector at lengths six and eight. [Boundary.lean](../../formal/dimer-width/DimerTransfer/Boundary.lean) cancels the split weights at both ends and proves the trace identity for the right-weighted sweep.

[Subset inversion](../../formal/dimer-width/DimerTransfer/Face.lean) recovers arbitrary joint weights on a finite link. The submitted table is positive and nonmultiplicative. Its auxiliary coefficient at $\{0,1\}$ is negative. This local identity alone does not provide the global reindexing of coverings.

[Reflection](../../formal/dimer-width/DimerTransfer/Reflection.lean) accounts for every ordered seam pair. [Errors](../../formal/dimer-width/DimerTransfer/Errors.lean) proves the scalar roundoff allowance and propagates entrywise enclosures to a bound on the trace. [Endpoint](../../formal/dimer-width/DimerTransfer/Endpoint.lean) independently checks the exact logarithm inequality via eight odd terms after range reduction. Given the hypotheses below, [cubic_finite](../../formal/dimer-width/DimerTransfer.lean#L54) proves

$$
 \frac{\log M_L}{L^3} \ge 0.4497599113198 -
 \frac{6\log 2+(13/2)\log 4}{L}.
$$

The [limit step](../../formal/dimer-width/DimerTransfer/Limit.lean) removes the explicit finite-size loss. [cubic_claim](../../formal/dimer-width/DimerTransfer.lean#L76) rounds the resulting lower bound down to 0.4497599113.

| Required input | Remaining proof |
|---|---|
| [Geometry](../../formal/dimer-width/DimerTransfer.lean#L17), first three equalities | Reindex the four-layer sum by y-slices and both signed open sums by x-slices, including reflection of the eight-column section. Open sums indexed by n have n+1 slices. |
| Geometry, cover tower | Construct the actual layer-exchanging quotient and matching projections, prove their fiber weights and alternating assignments, and identify the ring trace. [Cover.lean](../../formal/dimer-width/DimerTransfer/Cover.lean) proves the binary assignment comparison and its iteration given those decompositions. |
| [Checks](../../formal/dimer-width/DimerTransfer.lean#L41) | Supply the rank-72 trial enclosures and both positive-vector comparisons on $2^{24}$ and $4^{13}$ states. Connect the concrete sweep, rounding and integer reductions in the program to those hypotheses, or give direct exact certificates. |
| Entropy limit | Identify the stated physical entropy with the limit for the labelled torus sums. Existence and that identification are inputs. |

The cubic theorem is a conditional lower bound. The Python run, the geometric hypotheses and the literature upper endpoint 0.4576 have no Lean certificates here. A useful next proof is the first reindexing, which involves only the four-layer slab and no numerical witnesses.

## Replay

From this directory in the trusted H1 checkout, with the pinned Lean toolchain and mathlib dependencies available, run


The explicit Lake target leaves the original default targets and paper packages unchanged. The audit pins the project proof sources, checks the H1 nonce reports, and compares them with the compiled declarations. Use local mode only on the reviewed checkout. It disables the nested H1 sandbox that blocks the Aesop dependency here. The diagnostic reads the proof bodies separately and adds no lemmas to the proof library.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
