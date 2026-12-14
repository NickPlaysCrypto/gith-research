# H1Methods

A shared Lean library for reusable proof techniques. The first three modules isolate algebraic arguments from [OpenAI’s December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026). The proofs here were written directly against H1’s pinned Mathlib. They have no dependency on the OpenAI Lean project.

## Use in another Lake project

For a project at `h1-lean-prover/papers/<name>`, add this dependency to its `lakefile.toml`. For another location, adjust the path relative to the consuming project.

```toml
[[require]]
name = "h1Methods"
path = "../../lean-methods"
```

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake update h1Methods` and `lake build H1Methods` in the consumer. Import the whole package or one module.

```lean
import H1Methods

open H1Methods Polynomial

example {A : Type*} [Ring A] {e : A} (he : e * e = e) {k i : ℕ}
    (hi : 0 < i) (hik : i < k) :
    (BitFilter.gate (C e + X) k k).coeff i = 0 := by
  rw [BitFilter.low_coeff he hik, if_neg hi.ne']
```

[Examples.lean](../../formal/lean-methods/Examples.lean) uses only the public import. The library is opt-in. External submissions must still satisfy the target project’s import rules.

## [Signed transfer methods](SIGNED_TRANSFER.md)

Six modules formalize the paired endpoint observations and the exact one-row matrices. They also establish a rank-one invariance test, a total variation bound, three moment obstructions under interval hypotheses and a common-zero theorem under explicit error bounds. The [guide](SIGNED_TRANSFER.md) separates the algebra from the lattice inputs.

## [Papers Wanted methods](PAPERS_WANTED.md)

Eight modules extract reusable proof steps from the Left to Solve review. The [guide](PAPERS_WANTED.md) connects each method to a source and states its assumptions. Import the specific module or use the umbrella above.

- `Crossings` bounds the energy of disjoint rows and decodes a ternary marker. `TiedSums` preserves coefficient sums under bounded corrections. `FiberKill` proves tensor cancellation after restricting the words. `Reserve` aligns two free slots while retaining future capacity.
- `Travel.obstruction` proves the permutation lower bound for all odd n ≥ 53 coprime to three, including generation and reachability.
- `Radix`, `BinaryRows` and `Walsh` implement the determinant construction at single dyadic block sizes. `Walsh.interval` uses the contraction from `FiberKill` to prove orthogonality. Combining unequal blocks for the all-orders asymptotic estimate remains separate.

## What to reach for

### [BitFilter](../../formal/lean-methods/H1Methods/BitFilter.lean) · 14 theorems

Use this to eliminate low powers of a perturbation of a projection, including a matrix projection. The [bit identity in the Dedekind zeta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L10252-L10313) motivates the construction.

`gate x m n` uses a Pascal recurrence with weights `x` and `1 - x`. At positive orders the result is divisible by `x ^ m` and its complement by `(1 - x) ^ n`. The proof works over any ring. `eval_gate` shows that one integer polynomial evaluates to this filter in all such rings.

- `cubic` gives $3x^2-2x^3$ for $m=n=2$.
- `shift_dvd` shows $x^k\mid P_k(e+x)-e$ for $e^2=e$, $xe=ex$ and $k>0$, where $P_k(t)$ is `gate t k k`.
- `low_coeff`, `high_coeff` and `cancel_weights` isolate the constant $e$ and degrees $k$ through $2k-1$ in $P_k(e+X)$. Arbitrary left weights $W_i$ with $W_0=1$ need not commute with $e$.

The commutation assumption in `shift_dvd` matters. For the matrix units $e=E_{11}$ and $x=E_{12}$ over the integers, $ex=x$, $xe=0$ and $x^2=0$. Then $e+x$ is itself idempotent, so $P_2(e+x)-e=x$ is nonzero and cannot be divisible by $x^2$.

The angular decomposition, bounds on the size of coefficients and the zeta estimates lie outside this module.

### [Constraint](../../formal/lean-methods/H1Methods/Constraint.lean) · 8 theorems

Use this when the target solves a nonlinear equation and the interpolation samples do not. The [Leopoldt manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L775-L809) lifts the equation to a linear functional $L$. Given $L(b)=1$, `correct L b` maps $v$ to $v-L(v)b$ over any commutative ring.

- `vanishes`, `fixed_iff` and `idempotent` show this is a projection onto the kernel.
- `interpolate` preserves a finite weighted reconstruction of a lifted root. `transport` moves the correction through compatible linear maps.
- `preserves_congruence` gives $v-\operatorname{correct}(v)\in aV$ if $a$ divides $L(v)$, including when $a$ is a prime power.

The caller supplies the lift and factorization. A corrected vector can lie outside the image of the lift. There is no claim of a new root in the original coordinates or a bound on interpolation error.

### [Marking](../../formal/lean-methods/H1Methods/Marking.lean) · 3 theorems

Use this when unwanted summands in a convolution destroy divisibility. The [coefficient example](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1308-L1337) becomes the general identity

$$[Y^i X^{i+j}]\,p(XY)q(X)=p_iq_j.$$

`isolate` works over a semiring and keeps the factor order. `isolate_dvd` adds divisibility exponents in a commutative semiring. In Lean the outer variable records total degree and the inner variable records the first factor’s degree.

## How the modules connect

Declarations contains all public types, source locations, references within the library and axiom sets. The method atlas records the paper correspondences. Three compositions are new applications here. They need no theorem from the manuscript repositories.

- [Assembly](../../formal/lean-methods/H1Methods/Assembly.lean) · R03. `recover_marked` turns a correction into an idempotent, feeds it to the bit filter and marks one polynomial before a noncommutative product. At a readout coefficient equal to the identity, a weighted reconstruction returns the lifted root at order zero and vanishes at orders 1 through k−1. Supply the reconstruction, a factorization through the observation and a normalized direction. `cleared_interpolation` separately handles an unnormalized direction with a scaled result.
- [Joint](../../formal/lean-methods/H1Methods/Joint.lean) · R05 × R07. `marked_witt` recovers both divisibility gains even when neighboring terms in the unmarked convolution have small valuation. Both evaluations must use the same Witt vector x. Both support certificates are hypotheses.
- [Joint](../../formal/lean-methods/H1Methods/Joint.lean) · R01 × R02. `sparse_fiber` uses a signed injection missing one class, the descent estimate and simultaneous choice. A single eligible fiber is sparse and meets all finite tests if their nonnegative losses sum to at most its normalized count.

## Further reusable arguments

| Module | What it proves | What a caller supplies |
|---|---|---|
| [MixedDescent](../../formal/lean-methods/H1Methods/MixedDescent.lean) · A08, A18 | `mixed_descent` changes base from 3 to 2, then bounds a concave moment from below by the chord through the cap. `rank_one_count` counts joint successes without assuming independence. | Signed classes, density, finite averages and cap for the first result. Odd dimensions, localization counts and the precise converse for the second. Neither result proves a Selmer mean or a limiting density. |
| [Comparison](../../formal/lean-methods/H1Methods/Comparison.lean) · R02, R31 | `select_from_slack` converts compatible measurements and local bounds into a simultaneous choice. `exclude_survivor` rules out persistent positive linear cost under a fixed budget. | Common measurements, weights and estimates. The library does not construct a tensor functional or a Galois orbit. |
| [WittEnergy](../../formal/lean-methods/H1Methods/WittEnergy.lean) · O745 | Over a commutative ring of prime characteristic p, `pow_mul_coeff_dvd` splits off the Teichmüller digit and truncates the nilpotent tail. `eval_pow_mul_dvd` gives divisibility by x₀ raised to max(eD−E,0) after substituting the digits of xᵉu. | On every support monomial the weight with pⁱ must be at least D and the weight with i·pⁱ at most E. Directional vanishing and the height estimates remain separate. |
| [Multiplicity](../../formal/lean-methods/H1Methods/Multiplicity.lean) · A28 | `matrix_counts` uses overlaps of two eigenbases, the rectangular Gram identity and two capped quadratic payoffs. `matrix_ratios` bounds singletons below by 2N/3 and occupied columns **plus 2b** below by 5N/6. | Squared column norms ≤ multiplicities, Hermitian correction of positive index ≤ b, total multiplicity + 2b ≤ N, trace ≥ N and squared Frobenius norm ≤ 4N/3. The analytic zero model and estimates are separate. |
| [Capacity](../../formal/lean-methods/H1Methods/Capacity.lean) · O435–436 | `flow_of_experiments` passes an antitone limit, corrects the information by a cubic term, constructs a conserved flow with positive root mass and bounds the potential on each ray. `unit_ray` gives an obstruction at r = 1. | Bounded branching, 0 < r < 1, c > 0, bounded nonnegative antitone data, persistent root information and `ProductEstimate` at each stage. The posterior identities and converse require further work. |
| [Blocks](../../formal/lean-methods/H1Methods/Blocks.lean) · O010 | `det_palindromic` splits the reflected pencil by a shear without dividing by two. `det_ne_zero_of_palindromic_certificate` combines it with reordering, reduction and an injective scaled lift. | The modular pencil identity and nonvanishing determinants for T, P, P+Q and P−Q. The numerical trace in the atlas is a separate computation. |

### Three more applications

- [Cap](../../formal/lean-methods/H1Methods/Cap.lean) · A09. For unit vectors with inner product at least a against a unit center z and off-diagonal inner products at most b, subtract a·z. When 0 ≤ a ≤ 1 and b < a², `scaled_occupancy` gives (a²−b)n ≤ 1−b. Compared with subtracting z, the gain in the coefficient is (1−a)². At a = 1/2 and b = 0 this gives n ≤ 4 while the unscaled estimate has zero coefficient. See [Examples.lean](../../formal/lean-methods/Examples.lean). The comparison with a supplied mean and the one-exception bound are separate results. No historical novelty claim is intended.
- [Balance](../../formal/lean-methods/H1Methods/Balance.lean) · A16. `balanced_iff` treats independently placed cuts. `balanced_walk` turns rational cancellation of integer weights into one closed walk using a nonsingular row minor and its adjugate. The retained word repeats by the absolute determinant. Inserted cycles preserve the old visits. The user supplies legal transitions, closed cycles, a feasible support and its minor. No determinant size bound is assumed as a conclusion.
- [Amplification](../../formal/lean-methods/H1Methods/Amplification.lean) · A22. For positive odd p, positive n and a primitive root z of order p²n, `gauss_lift` gives G(p²n,z) = p G(n,z^(p²)). `gauss_exact_of_shrinking` uses compatible roots and arbitrarily accurate approximations along odd powers in a metric field with p nonzero. Supply the analytic estimate. The module stops before evaluating the phase and deducing quadratic reciprocity.

## Replay

From this directory, with the pinned Mathlib dependencies available, run

The local audit covered 263 named theorems and 55 definitions. It found no placeholders and only `propext`, `Quot.sound` and `Classical.choice`. The verified statements have exactly the hypotheses in the exported types. Paper-specific applications may need additional theorems.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
