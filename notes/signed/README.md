# Signed partitions with largest part nine

Partial results on [MathOverflow 151173](https://mathoverflow.net/questions/151173) and [Left to Solve mo-151173](https://lefttosolve.com/p/mo-151173). The unrestricted existence question remains open in this work. No external submission.

Write Fₖ = ∑ⱼ a(k,j) X^(kj), with a(k,0) = 1 and all entries ±1. Put G = ∏ₖ₌₁⁹ Fₖ. Degrees below refer to G. Add nine for the shifted product in the original question. A prefix is flat if each coefficient belongs to {−1,0,1}. A geometric row has a(k,j) = a(k,1)^j, so it is constant or alternating.

## What Lean proves

| File and theorem | Result |
| --- | --- |
| [Seed.lean](../../formal/signed-partitions/Seed.lean) · SignedPartition.seed112 | A single choice of all signs keeps G flat through degree 112, hence the shifted product through 121. Rows 2–9 are geometric through degree 51. Row 2 deviates at j = 26. |
| [Deviation.lean](../../formal/signed-partitions/Deviation.lean) · Partition.deviation56 | Every signing flat through degree 73 must deviate in some row k between 2 and 9 at an exponent kj ≤ 56. Row 1 is unrestricted, as are all signs beyond degree 56. Partition.necessary applies this to the infinite problem. |
| [Tails.lean](../../formal/signed-partitions/Tails.lean) · Tails.unbounded_odd_tails | If every row eventually repeats or sign-reverses a block of odd length, the coefficients are unbounded. Each row can choose its own length, start and sign. |
| [Tails.lean](../../formal/signed-partitions/Tails.lean) · Tails.necessary_tail | In any full solution one fixed row defeats every odd length L and both signs s. For every cutoff N, some j ≥ N satisfies a(k,j+L) ≠ s a(k,j). |

The finite construction adapts the convolution certificate in [masmt555's reduction](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/reductions/mo-151173.R1.lean#L294-L352). The problem definition follows the [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/statements/mo-151173.lean). These checks use local definitions equivalent by unfolding to the corresponding statement definition.

### Why the infinite obstruction works

For a row with an odd block length L and eventual multiplier s, multiply the series by 1 − s X^(kL). The result is a polynomial. At either 1 or −1 the first L contributions are odd and every later contribution is even, so the polynomial cannot vanish there. Among rows 1, 3 and 5 two multipliers agree. Those two filters have a common linear factor, since both exponents are odd. The product of all row polynomials is therefore a double signed difference of a bounded series if G is bounded. Once this double difference has finite support, the first difference must terminate too. Otherwise its signed constant tail would force linear growth. This forces a root at the shared sign, contradicting the odd value.

### Why the finite exclusion works

[Tight.lean](../../formal/signed-partitions/Tight.lean) evaluates truncated rows at 512. For each d, multiplication of the packed integers gives the correct product modulo 512^(d+1). A flat product through d must be within 3·512^d/2 of a multiple of 512^(d+1), by the geometric sum bound. Only this implication is needed. The checker tries 256 choices for rows 2–9 through 56, branches freely in row 1 and then branches over every fresh sign in every row through 73. Lean reduces this closed calculation with `decide +kernel`. Deviation.lean proves every allowed signing would follow a surviving branch.

## Exact integer checks outside Lean

verify.py uses Python integers and the masks in Seed.lean.

* The first 113 coefficients are flat. At degree 113 the old terms contribute 13. Only row 1 can contribute a new sign, giving 12 or 14.
* The first 66 degrees already prevent **any** extension of those row entries through 131. Each new term starts at 67 or later. Two new terms would have total degree at least 134. Hence the coefficient vector in degrees 67–131 is b + A x, where b is fixed, each column of A shifts a product omitting one row, and each entry of x is ±1. For a flat output, parity fixes its absolute value vector z. The script checks an integer vector y for which
  |y·b| = 15572 > 11962 + 3596 = ‖Aᵀy‖₁ + |y|·z.
  This violates the triangle inequality for every x. The displayed vector is checked directly without an optimizer.
* If rows 2–9 remain geometric through 52, the exhaustive residue search has 12 prefixes at 52, 536 candidates at 82, and none at 83. At these precisions the suffix also enters linearly because 2·53 > 83. Coupled with the witness, **52 is the sharp latest first deviation for flat prefixes through any chosen degree from 83 through 112**. Lean proves the upper bound 56. The sharper upper bound 52 relies on the Python enumeration.

The search for the witness itself was capped. No conclusion about unrestricted existence follows from that cap. The remaining problem is to produce compatible flat signs for all degrees or to rule out some finite horizon without restricting the rows.

## Replay

From this directory on the suite checkout with the Lean 4.33.1 Mathlib cache, use a fresh output directory. The two finite kernel calculations may take several minutes each to elaborate and replay.

The five printed axiom lists contain only propext, Classical.choice and Quot.sound. No native decision procedure or extra axiom is used. The product and tail claims are local results. Neither open extension step in the published reduction is settled.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
