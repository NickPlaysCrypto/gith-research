# Four inverse spectral methods in Lean

The [entry point](../../../../formal/lean-methods/H1Methods/InverseSpectral/All.lean) exposes four methods under `H1Methods.InverseSpectral`. Use it with the existing [Lake package](../../README.md). It is opt-in. The default import and its reviewed source list stay unchanged.

```lean
import H1Methods.InverseSpectral.All
open H1Methods.InverseSpectral

example {K : ℕ} (h : LowerBound.Separates 199 K) : 51 ≤ K :=
  LowerBound.necessary (by decide +kernel : Nat.Prime 199) (by decide) h
```

## 1. A difficult pair forces a lower bound

**Use when** a finite identifying test looks successful. Construct distinct objects giving precisely the same readings up to the proposed boundary.

For prime p ≥ 5, let a parameter be a nonzero residue s. Accept equality or inversion modulo p. At frequency k count integer pairs (a,b) with both entries of parity k, satisfying

\[
 (1+s)a+(1-s)b\equiv 0\pmod {2p}.
\]

The positive rectangle has \(|a|\le k, |b|\le k-2\). The negative rectangle interchanges these widths. [LowerBound.necessary](../../../../formal/lean-methods/H1Methods/InverseSpectral/LowerBound.lean#L65) proves that if the counts at frequencies 2 through K distinguish every inequivalent pair, then

\[
 K\ge\left\lceil(p+3)/4\right\rceil .
\]

[LowerBound.sharp_witness](../../../../formal/lean-methods/H1Methods/InverseSpectral/LowerBound.lean#L41) exhibits two admissible, inequivalent parameters with this exact first difference. For p ≥ 7 take s = (p−3)/2 and t = −4. For p = 5 use 1 and 2. For the three smallest primes the endpoint checks reduce in Lean's kernel.

[Lattice.first_split](../../../../formal/lean-methods/H1Methods/InverseSpectral/Lattice.lean#L155) proves a stronger statement about the auxiliary congruences 5b ≡ a and 5b ≡ 3a for **every odd modulus at least 13**. Before the cutoff, parity confines points to the central lines, and stretching the second coordinate by three gives a bijection. At the cutoff a point on a parallel line forces strict inequality. For p ≡ 1 modulo 4 it appears on the negative side. For p ≡ 3 it appears on the positive side. [Lattice.spin_prefix_iff](../../../../formal/lean-methods/H1Methods/InverseSpectral/Lattice.lean#L230) transfers this to the two spin parameters for primes at least 13.

**Limit.** Necessity does not imply that the cutoff suffices for every pair. The geometric application also needs the analytic curl multiplicity formula and the classification of oriented lens spaces. Neither is assumed as an axiom here.

## 2. Mixed fourth traces reveal a coupling

**Use when** named matrix sites admit controlled shifts. Write F(A) for the fourth trace moment. For annihilating matrices P and Q with PQ = QP = 0, [Trace.mixed_fourth](../../../../formal/lean-methods/H1Methods/InverseSpectral/Trace.lean#L30) gives

\[
 F(A+P+Q)-F(A+P)-F(A+Q)+F(A)=4\operatorname{tr}(PAQA).
\]

Two distinct diagonal probes of strengths t and s give \(4tsA_{ij}A_{ji}\). [Trace.pair_square](../../../../formal/lean-methods/H1Methods/InverseSpectral/Trace.lean#L73) specializes to symmetric matrices, and [Trace.block_square](../../../../formal/lean-methods/H1Methods/InverseSpectral/Trace.lean#L98) covers disjoint weighted masks. The cleared identities hold over commutative rings. [Trace.recover](../../../../formal/lean-methods/H1Methods/InverseSpectral/Trace.lean#L122) proves equality of two symmetric matrices with nonnegative off-diagonal entries over a linearly ordered ring, given matching baseline and single-site second and fourth moments and matching two-site fourth moments at unit shifts.

**Limit.** Probe identity matters. In characteristic two the multiplier vanishes. Without sign information a squared magnitude leaves ambiguity. This theorem does not validate the compressed graph benchmark.

## 3. Cancellation removes one uncertain signed atom

**Use when** \(m_n=\int x^n\,d\mu-cb^n\) is available to finite degree, with a positive measure and explicit integrability. The unknown c cancels in

\[
 m_{n+2}-2b m_{n+1}+b^2m_n=\int (x-b)^2x^n\,d\mu.
\]

[Atom.eliminate_weighted](../../../../formal/lean-methods/H1Methods/InverseSpectral/Atom.lean#L36) proves the identity. [Atom.hankel_nonneg](../../../../formal/lean-methods/H1Methods/InverseSpectral/Atom.lean#L101) tests arbitrary finite polynomial squares. [Atom.localized_nonneg](../../../../formal/lean-methods/H1Methods/InverseSpectral/Atom.lean#L116) incorporates x(R−x) for support in [0,R]. [Atom.mass_above](../../../../formal/lean-methods/H1Methods/InverseSpectral/Atom.lean#L131) turns a negative localized witness and nonnegative support into strictly positive measure above R.

**Limit.** This is a conditional certificate. To infer anything about measured honeycomb jumps one must still justify the representation and test the entire allowed range of b and the input intervals. The physical counts and entropy are separate questions.

## 4. A double zero repairs an erasure

**Use when** two polynomial channels satisfy a reciprocal relation over a characteristic-zero integral domain. [Reciprocal.two_term](../../../../formal/lean-methods/H1Methods/InverseSpectral/Reciprocal.lean#L33) shows that a polynomial supported on at most two indices and vanishing with its first derivative at one is zero. [Reciprocal.recover_pair](../../../../formal/lean-methods/H1Methods/InverseSpectral/Reciprocal.lean#L88) uses this to recover both channels when one paired coefficient is missing in the prefix through the middle. Only the differences must satisfy the degree bounds. Both candidates must have the same correction in the reflection formula and matching first-channel values and derivatives at one.

[Reciprocal.erase_before_middle](../../../../formal/lean-methods/H1Methods/InverseSpectral/Reciprocal.lean#L144) also allows omission of the middle when an extra nonzero root distinguishes the spacing of the three remaining exponents. For the lens application the reflection width is 2(q−2), and a missing frequency k corresponds to index k−2.

**Limit.** Erasure means the missing index is known. The polynomial assumptions still need to be established for actual spectral data.

## Verification and reuse

Run from the directory containing `lakefile.toml` in `lean-methods`.


The verifier runs the H1 source and nonce-bracketed axiom checks, replays the six modules using Lean's kernel checker, and compares declarations, dependencies, locations and hashes against the index. After intentional changes use `--write` to rebuild the index after verification. The source checker needs a host where its OS sandbox can start. The module has 43 theorems and 11 definitions. The only reported dependencies outside the kernel's rules are the standard axioms `propext`, `Classical.choice` and `Quot.sound`. These are local checks. No external submission or priority claim is implied.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../../VERIFY.md) for available replays.*
