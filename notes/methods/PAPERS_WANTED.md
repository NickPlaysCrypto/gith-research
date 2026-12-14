# Reusable methods from Papers Wanted

December 12, 2026 · [H1Methods setup and replay](README.md) · [Examples](../../formal/lean-methods/Examples.lean) · Checked declarations

The earlier review picked five constructions. This library extracts the steps below directly over Mathlib. It also formalizes two follow-ups from the working notes. Source links pin the contributors’ arguments. No external proof project is imported. The library is opt-in and does not change how H1 scores blind attempts.

## Which lemma to import

| When the obstacle is… | Use | What still needs a problem-specific argument |
|---|---|---|
| One direction must reveal the source while the reverse direction amplifies a signal | [Crossings.decode, disjoint_energy, coherent_energy](../../formal/lean-methods/H1Methods/Crossings.lean) | Construct the cut. Prove unique marked exits and the layer counts. The energy bounds here use real sums. The normality and full complex operator-norm argument remain in [@marcusbuffett’s proof](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/mo-158834.lean#L199-L263). |
| Moving sparse exponents could change a carry | [TiedSums.gap, same_fiber, coefficient, necessary](../../formal/lean-methods/H1Methods/TiedSums.lean) | Map each term to its original exponent and multiplicity vector. Show equal exponents give equal vectors. Bound the entire correction by D and choose spacing K > 2D. The proof also shows that one unit correction detects any broken tie. [@Solfanbtc](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/oeis-a345397.lean#L2279-L2299) supplies the application-specific exponent system. |
| Restricting a tensor square destroys global cancellation | [FiberKill.contraction, square](../../formal/lean-methods/H1Methods/FiberKill.lean) | Each retained word needs a complete set of auxiliary labels. The local sum over labels must vanish for **every** intermediate symbol when a coordinate decreases. Equal weights force such a decrease between distinct words. The signed seed and rank estimates are specific to [@masmt555’s solution and its credited predecessor](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/mo-265468.lean#L3-L20). |
| A join must use two slots without exhausting future capacity | [Reserve.align, bridge](../../formal/lean-methods/H1Methods/Reserve.lean) | Give at least 2(t+1) and 2(u+1) free slots on the two sides. The permutation aligns two, preserves the remaining budgets and adds two to total size. That only proves the scheduling step. [@ryansolves](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/arxiv-1805.00840.lean#L1267-L1294) establishes matching feasibility, including the alternating-cycle argument. |
| A word can hide its endpoint behind rotations or reflections | [Travel.track, terminal, budgets](../../formal/lean-methods/H1Methods/Travel.lean) | For a different action supply the displacement accounting and the terminal residue injection. For the doubling target these are proved here. The starting point is [@alireza-karimi’s 61-point argument](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/arxiv-2509.19162.lean#L67-L93). |

## A complete family of permutation lower bounds

Take n = 2m+1 and label points by residues modulo n. The three moves are the reflections x ↦ m−x and x ↦ m+1−x and the swap of 0 with m. All are involutions. Their products reach the whole symmetric group, as proved by [generates and reachable](../../formal/lean-methods/H1Methods/Travel.lean#L361).

For m ≥ 1 with 3 coprime to n, [doubling_bound](../../formal/lean-methods/H1Methods/Travel.lean#L321) proves that every word implementing x ↦ 2x has length at least

    m(m+1)/2 + (n−2)(m−1).

- The first term counts swaps. In either orientation, the net step counts form a complete residue system. Their least absolute values sum to m(m+1).
- The second term counts reflections. A capped distance changes by at most one per reflection. Its change at a swap cancels (n−2) times the token's signed step. One token must travel at least m steps.

[obstruction](../../formal/lean-methods/H1Methods/Travel.lean#L424) combines reachability with strict violation of ⌊n²/2⌋+4n for every eligible n ≥ 53. This is a statement about all lists of moves with the prescribed product. No graph enumeration, assumption of primality or conjecture about the exact distance is used.

| n | Lower bound | Proposed upper bound |
|---:|---:|---:|
| 53 | 1,626 | 1,616 |
| 61 | 2,176 | 2,104 |

## A complete binary determinant interval for one block

[@alireza-karimi’s signed construction](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/proofs/mo-261481.lean#L99-L163) motivated the radix readout. Here the final matrix has entries in {0,1}. Set q = 2ᵏ, b = 4q and N = 2(b−1)+6k+3. [Walsh.interval](../../formal/lean-methods/H1Methods/Walsh.lean#L121) proves that **every nonnegative integer below q^(b−1)** is the determinant of a binary integer matrix of order N.

| k | q | N | Guaranteed values |
|---:|---:|---:|---|
| 1 | 2 | 23 | 0 through 127 |
| 2 | 4 | 45 | 0 through 2³⁰−1 |
| 3 | 8 | 83 | 0 through 2⁹³−1 |

The proof has three reusable parts.

1. [Radix.readout and eliminate](../../formal/lean-methods/H1Methods/Radix.lean) evaluate a mixed-base determinant over a commutative ring. A weighted row operation reads the digits. Auxiliary rows are eliminated using the identity UW = Y with det U = 1.
2. [BinaryRows.cost](../../formal/lean-methods/H1Methods/BinaryRows.lean#L18) records the number of auxiliary rows needed for a term subtracted during elimination. Costs add. [digits](../../formal/lean-methods/H1Methods/BinaryRows.lean#L81) builds an arbitrary k-bit column times a binary row at cost 3k. For d = 2v+r the three intermediate rows are h, −h, −h. The coefficients 0, v+r, v return −dh. The shared v part uses the previous table recursively.
3. [Walsh.orthogonal](../../formal/lean-methods/H1Methods/Walsh.lean#L27) uses the same contraction lemma as the signed tensor argument. Deleting the constant row and column and recording negative signs gives a binary incidence matrix with Gram entries 2q on the diagonal and q elsewhere. [BinaryRows.encode](../../formal/lean-methods/H1Methods/BinaryRows.lean#L148) pays 3k rows for the digits and 3(k+1) rows to remove the uniform q term. Successive division covers the whole interval.

**Boundary of this result.** The draft for every sufficiently large N uses several unequal blocks in a single radix chain. The mixed radix identity is proved. Combining the binary blocks with the shift across each boundary and proving the asymptotic size estimate remain open in this formalization. No historical priority or external acceptance is claimed.

## Two calls from another proof

```lean
import H1Methods
open H1Methods

example (x : ℕ) (hx : x < 1073741824) :
    ∃ M : Matrix (Fin 45) (Fin 45) ℤ, BinaryRows.binary M ∧ M.det = ↑x :=
  Walsh.interval 2 x hx

example (w : List (Equiv.Perm (ZMod 53))) (hw : ∀ s ∈ w, s ∈ Travel.generators 53 26)
    (hd : ∀ x, w.prod x = 2*x) : 1626 ≤ w.length :=
  Travel.doubling_bound (m := 26) rfl (by decide) (by decide) w hw hd
```

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
