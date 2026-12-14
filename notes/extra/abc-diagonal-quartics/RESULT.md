# Effective abc on diagonal plane quartics

For a primitive integer point on x⁴+y⁴=cz⁴, choose z>0 and take absolute values of x and y. Assume c is positive and fourth-power-free. Write H=max(|x|,|y|,z) and rad(c) for the product of its distinct prime divisors. Axis points force c=H=1.

For points off the axes, an explicit rational abc inequality at exponent 5/4 with a positive integer constant K gives

    32 c³ z² ≤ K⁸ rad(c)¹⁰
    1024 c⁵ H⁴ ≤ K¹⁶ rad(c)²⁰.

The proof applies abc to |x|⁴+y⁴=cz⁴ and uses 2(xy)² ≤ cz⁴. For c≥K the second inequality gives H≤c⁸. Thus every coordinate ratio has logarithmic height at most 8 log(c), within the smooth-plane formula announced for this model over Q. This inference is conditional on abc. [Original statement files](https://alpo.ge/statements_only.tar.gz)

## Quantitative gap

Using rad(c)≤c yields log H ≤ 4 log K + (15/4)log c − (5/2)log 2. At c=17 the last two terms have positive sum. At n=3 the archive specifies K=2^(2^(2^126)). The Lean theorem constant_gap_at_17 proves that 4 log K alone exceeds the smooth-plane target 60^(2·10⁸)(1+log 17)+60^(4·10¹⁵). This compares upper bounds. The actual maximum on this curve is log 2, by Flynn and Wetherell. [Published classification](https://doi.org/10.4064/aa98-2-9)

## Connection to the general curve argument

On this family one can use f=X⁴/(cZ⁴). Over the algebraic closure the map has degree 16. Its fibers over 0, 1 and infinity lie on X=0, Y=0 and Z=0, respectively, and each contains four distinct points. This realizes the ratio 12/16 behind the exponent saving. Van Frankenhuijsen proves that effective abc yields a computable height bound on a given curve of genus at least two. Recovering the announced formula for arbitrary plane models also requires explicit control of the map and of the conversion back to coordinate heights. [Effective abc and curve heights](https://www.sciencedirect.com/science/article/pii/S0022314X01927696)

## Verification

Lean 4.33.1 compiled DiagonalQuarticABC.lean. Standalone leanchecker replayed the module against its imported environment. All eleven theorems passed the source and axiom checks recorded in verification.json. A separate compilation derived the formal abc premise from the archive's statement as a hypothesis. The H1 macOS wrapper failed while loading the installed Aesop module Aesop/Forward/State/Initial.olean. Its filesystem sandbox masks directories named State. The standalone replay used the same installed mathlib version.
