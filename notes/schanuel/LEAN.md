# Lean verification of the scalar laws

12 December 2026 · [Applications](SCIENCE.md) · [Proof draft](ARITY.md) · Replay script

## Main statements

[`Witnesses.five_observables`](../../formal/schanuel-spectra/Witnesses.lean#L161) proves this implication. Assume the [numerical Schanuel statement](../../formal/schanuel-spectra/FixedValues.lean#L17). There are real solutions of the five specified equations for which the five observables are algebraically independent over $\mathbb Q$ after inclusion in $\mathbb C$. The theorem selects all five solutions inside rational intervals. It has no independence or existence hypothesis beyond the one Schanuel input.

| Row | Quantity in the independence theorem | Open interval for the argument $Y$ |
|---|---|---|
| Curie–Weiss | $m=Y-1/2$ | $(0.93,0.94)$ |
| Logistic | Negative of the optimizer, $Y$ | $(0.40,0.41)$ |
| Inverse Langevin | $x=Y/2$ | $(3.59,3.60)$ |
| Gravity | $kh=Y/2$ | $(2.39,2.40)$ |
| Capillary–gravity | $2kh=Y$ | $(1.30,1.31)$ |

The [model equations](../../formal/schanuel-spectra/Witnesses.lean#L125) use the parameters of the table in [the science note](SCIENCE.md#3-five-fixed-numbers). The optimization equation is the stationarity condition. Uniqueness, optimality, branch stability and the 36-digit prefixes are outside this Lean statement.

* [`Witnesses.exists_residual`](../../formal/schanuel-spectra/Witnesses.lean#L79) proves existence in each interval without Schanuel. It applies a Taylor estimate at $Y/4$, raises bounds to the fourth power, checks opposite signs and applies the intermediate value theorem.
* [`Separation.five_from_intervals`](../../formal/schanuel-spectra/Separation.lean#L237) applies to **any** five arguments satisfying the rational exponential equations and the interval constraints on their real parts. To rule out linear dependence, order the cubic kernel last. If a new argument is a rational combination of earlier ones, isolate a term $qX$ and call the rest $b$. Earlier algebraic independence lets us specialize a cleared polynomial identity at $X=(\alpha-b)/q$ for a rational zero $\alpha$ of the new numerator. This forces the indicated $X$ to be a rational zero or pole of an earlier linear kernel. Thus $b$ is rational, hence zero. The interval inequalities rule out the resulting endpoint ratios.
* [`FixedValues.rational_graph`](../../formal/schanuel-spectra/FixedValues.lean) applies Schanuel to a linearly independent tuple whose exponentials lie in its generated field. Lean proves algebraic independence from the resulting transcendence degree bound. The proof uses this step inductively in the separation argument. [`Witnesses.undo_scaling`](../../formal/schanuel-spectra/Witnesses.lean) transfers the result to the physical quantities.

## Results independent of numerical Schanuel

| Declaration | What Lean proves |
|---|---|
| [`GroupRank.coefficient_rank`](../../formal/schanuel-spectra/GroupRank.lean#L188) | The actual Fréchet derivative of the normalized real coefficient map has image dimension $2d$ for all $d$ with distinct nonzero rates. Coordinates are rates and scaled weights. |
| [`GroupRank.factor_bound`](../../formal/schanuel-spectra/GroupRank.lean#L196) | A local differentiable factorization of that map through $\mathbb R^k$ requires $k\ge 2d$. This concerns recovering the coefficient vector. |
| [`PowerDegree.degree_bound`](../../formal/schanuel-spectra/PowerDegree.lean#L121) and [`contraction`](../../formal/schanuel-spectra/PowerDegree.lean) | For an irreducible $p$ with nonzero constant coefficient and a power relation $v^N=c u^k$, every nonzero annihilator $q$ of $v$ satisfies $\deg p\le g\deg q$, where $g$ is the gcd of occupied exponents of $p$. The matching contraction gives a polynomial of degree $\deg p/g$ for $u^g$. |
| [`GroupDegree.law_irreducible`](../../formal/schanuel-spectra/GroupDegree.lean#L50) and [`group_bound`](../../formal/schanuel-spectra/GroupDegree.lean#L85) | The group polynomial is irreducible over the rational function field for distinct nonzero rates and nonzero scaled weights. With the linear coefficient of the denominator nonzero, the power relation forces degree at least $d$. [`linear_coeff_pos`](../../formal/schanuel-spectra/GroupDegree.lean) verifies that coefficient condition for positive real rates and $d>0$. |
| [`Science.lean`](../../formal/schanuel-spectra/Science.lean) | Equivalences for weighted logistic stationarity, signed mean-field magnetization, Frumkin coverage, inverse Langevin and waves under the indicated domain assumptions. |

The degree comparison works over a characteristic-zero base, in an algebraically closed normal extension, with $u,c\ne0$ and the relevant roots of unity already in the base. The comparison and the contraction are separate statements. For a concrete step the power relation and field hypotheses still have to be supplied.

## Rank two for a finite sequence of equations

[The proof and the translation from analytic formulas](DERIVATIONS.md) explain how to apply the new lemmas. These results use differential algebra. They have no numerical Schanuel argument.

| Lean result | What it proves |
|---|---|
| [Directional.frozen_solution](../../formal/schanuel-spectra/Directional.lean#L60) | A derivation killing the coefficients of a nonzero polynomial relation kills the exponential argument when that argument is transcendental over the coefficient field. The exponential must be nonzero and follow the differential chain rule. No simple-root assumption. |
| [Recovery.recover_direction](../../formal/schanuel-spectra/Recovery.lean#L155) | Given a first dependent call and a normalized irreducible relation at the shifted coordinates, a direction killing the call coefficients kills all rows translated to a chosen coefficient root. The exponential of that root can lie in the ambient field. |
| [MovingPole.rank_two](../../formal/schanuel-spectra/MovingPole.lean#L88) | A call with the first affine dependence for $xe^x=s(x-a)$ has a nonzero Jacobian minor. The [direct call](../../formal/schanuel-spectra/MovingPole.lean#L121) is normalized with degree one and minor $-s$. [A single gradient](../../formal/schanuel-spectra/MovingPole.lean#L151) cannot generate both rows of a nonzero minor, even after extending scalars. |
| [TowerRank.locate](../../formal/schanuel-spectra/TowerRank.lean#L67) and [tower_rank_two](../../formal/schanuel-spectra/TowerRank.lean#L97) | For any finite length, locate the necessary equation and derive a nonzero two-by-two minor. The hypotheses specify a flag of exponent spaces with the Ax dimension bound, how their membership corresponds to earlier fields, coordinate derivations on those fields and all step equations. They do not specify the necessary index, the affine dependence, or the rank of any step. |

**Remaining proof work.** Lean does not yet construct these fields, derivations and dimension bounds from arbitrary analytic formulas. The proof of Ax, the generic-line and germ arguments, and the analytic chain rule interpretation of a unary formula are outside the audit. For general curves the directional result needs to be combined with the first dependence, translation, linear algebra and degree comparison. The general solution-count theorem, stronger independence over a field of implicit solves, group determinant formula and Planck widths also remain outside this audit.

## Independent shifted averages

[ShiftWindows.shift_transfer](../../formal/schanuel-spectra/ShiftWindows.lean#L86) checks the finite counting argument for [geometric logistic averages](ENSEMBLES.md). Take $m+1$ blocks of length $m$. Assume that $m$ adjacent differences formed with coefficient matrices have $m^2$ jointly algebraically independent entries and that independence of any shifted block implies independence of the first. Lean proves independence of that first block. The analytic convergence, differential Ax theorem, independence of the window entries, interpolation and applications to smooth circuits and random sampling remain written arguments.

## Schanuel dependency

The local statement is a proposition passed to the proofs as a parameter. Its type was checked locally against the signature of [the upstream declaration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L14). The locally installed project uses Lean 4.33.1. The [pinned upstream project](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain) uses 4.34.1. No upstream proof was imported or replayed here. After building both developments in a compatible environment the intended application is `Witnesses.five_observables OAI.NumberTheory.Transcendence.schanuel`. That combined build remains untested.

## Local replay

**Passed locally on 12 December 2026.** H1 accepted 105 proofs with zero placeholders. All twelve modules compiled from scratch and passed kernel replay. The import audit covered 133 declarations, including 28 definitions and abbreviations. The four modules on derivations and towers contributed 31 proofs and four definitions. The shifted-window module contributed another four proofs. The axiom reports agreed and used only the three standard axioms listed below.

From the H1 repository root in the same trusted checkout, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` in `papers/dimer-width`, run


The script pins all twelve sources by SHA-256. H1 checks a combined source with the local imports expanded and anonymous sections closed. It requires nonce-protected axiom reports and zero placeholders. It then builds each original module from source in a fresh output directory, invokes `leanchecker` on each and compares the imported declarations with the source audit. It allows only `propext`, `Classical.choice` and `Quot.sound`. An explicit theorem hypothesis is part of the type and does not appear in the axiom list. The original two root-count proofs are a separate audit.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
