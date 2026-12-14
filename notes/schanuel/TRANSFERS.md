# One obstruction in probability, spectra, delays and radiation

12 December 2026 · Written results for review. [Proof of the counting result and precise formula model](SOLVES.md) · Finite checks.

The [earlier Planck argument](README.md) excludes whole classes of formulas. The extension counts how many times a formula has to go outside a class. For instance, an Erlang quantile gap is a single number or function, but both endpoints have to be obtained separately in the model. There is also a geometric test that distinguishes allowed operations of the same level.

**Evidence.** The results for functions here use Ax's differential theorem and do not depend on a proof of numerical Schanuel. The claims at fixed algebraic inputs use complex Schanuel as in the earlier verification record. Neither the new counting proof nor the transfers are Lean-checked or independently reviewed. The original two Lean lemmas cover part of the polynomial argument only. No claim of priority.

## An elementary test for independence

Suppose a finite family of targets satisfies $e^y=R_y(y)$ with each rational function nonconstant in its argument and all its finite zeros and poles simple after cancellation. The coefficients are in the algebraically closed starting field. For functions take nonconstant branches. For numbers take nonzero targets. In this section the auxiliary list is empty.

At a first rational dependence modulo constants, write $y=\gamma+\sum q_j y_j$. For numbers $\gamma=0$. Equation (1) in [the proof](SOLVES.md) makes the predecessors algebraically independent over the base. Clearing denominators with $N>0$ gives a rational function identity

$$
 R_y\left(\gamma+\sum q_j X_j\right)^N
 =e^{N\gamma}\prod_j R_{y_j}(X_j)^{Nq_j}.
$$

Take a finite zero or pole $\alpha$ of the left kernel. For $q_j\ne0$, its preimage in the variable $X_j$ must be a finite zero or pole on the right. Hence $(\alpha-\gamma-\sum_{\ell\ne j}q_\ell X_\ell)/q_j$ must belong to the base field. All the other coefficients vanish, and comparing orders gives $q_j=\pm1$. A positive sign preserves zero and pole sets up to translation. A negative sign exchanges them up to reflection and translation. This is a quick way to rule out all dependencies. Repeated roots require a different multiplicity comparison.

## 1. Probability and statistics

Write $E_d(X)=\sum_{j=0}^d X^j/j!$. Take a Poisson process of rate one. The time to event $d+1$ exceeds $x$ precisely if there have been at most $d$ arrivals at time $x$. Its upper-tail quantile $x_d(q)$ therefore satisfies

$$
 q=e^{-x}E_d(x),\qquad e^x=E_d(x)/q,\qquad 0<q<1.
$$

This is the [integer-shape incomplete gamma identity](https://dlmf.nist.gov/8.4#E10). The tail decreases strictly on $x>0$ since its derivative is $-e^{-x}x^d/d!$. For $d\ge1$, $E_d'=E_{d-1}$ and $E_d-E_{d-1}=X^d/d!$, so $E_d$ has $d$ distinct roots. Thus the level is $d$. The case $d=0$ is $-\log q$. For $d=1$ it is $-1-W_{-1}(-q/e)$.

For functions take $q=ct$ for distinct positive constants $c$ on a common interval where all chosen probabilities lie in $(0,1)$. For numbers take distinct algebraic $q$ at each $d$. The test above forces the positive sign, equal degrees and a translation preserving a finite nonempty set, hence translation zero. Identical quantiles would force equal $q$. This proves joint independence across all the indicated degrees $d\ge1$ and levels, in the sense of every finite subfamily.

**Consequences.** For shape $d+1\ge3$ the quantile function has no finite formula using algebraic operations, exp, log and ordinary Lambert $W$, even with unrestricted nesting and arbitrary constants. The difference $x_d(t/2)-x_d(t)$ requires two solves of level at least $d$, and two suffice. The analogous numerical claim holds at algebraic $t\in(0,1)$ using complex Schanuel. [A chi-square variable with $2(d+1)$ degrees of freedom](https://www.itl.nist.gov/div898/handbook/apr/section1/apr165.htm) is twice this waiting time in distribution.

| Number | Certified decimal prefix | Necessary solves above level 1 |
|---|---|---|
| Median time to event 3 | 2.674060313723560317913457264591694989 | One at level 2 or higher |
| 95th percentile of chi-square with 6 degrees of freedom | 12.591587243743979483569437145717405228 | One at level 2 or higher |
| 95th percentile minus median of time to event 3 | 3.621733308148429423871261308267007624 | Two at level 2 or higher |

The last row is a linear combination of the previous two, so the three rows together are dependent. The first two are algebraically independent even over the field allowing level-one solves. The digit statements use rational bounds alone.

## 2. Delay differential equations and control

Let $D$ denote time differentiation in this paragraph. For the scalar delayed equation

$$
 \prod_{j=1}^d(D+j)f(s)=a f(s-1)
$$

the mode $f(s)=e^{xs}$ gives $e^x=a/\prod_{j=1}^d(x+j)$. Take $a\ne0$ algebraic and exclude $x=0$, or take $a=t$ varying and choose local analytic branches at regular values. The finite poles are distinct. The independence test forces a positive sign, matching degrees and zero translation, hence identical branches and parameter. Each distinct characteristic root has level $d$. The same argument covers a fixed set of distinct algebraic rates in place of $1,\ldots,d$. Here we count the roots themselves and make no stability claim.

**Control case.** Replacing every rate by $1$ changes the polynomial to $(X+1)^d$. Each branch now reduces to $x=dW(e^{1/d}a^{1/d}/d)-1$ with the appropriate choices of roots and branches. Multiplicity can change the necessary solves even with the same order of the differential equation.

**Transfer to matrices.** For $f'=Af(s)+Bf(s-1)$ the characteristic polynomial in the two variables is $\det((XI-A)T-B)$ with $T=e^X$, by substitution. For algebraic matrices with $B$ invertible and this bivariate polynomial irreducible over $\overline{\mathbb Q}$, each nonzero characteristic root has level equal to the number of distinct eigenvalues of $A$. The constant term is $\det(-B)$ and the leading term is $\det(XI-A)$. Apply the one-target theorem. If it factors, use the factor containing the root. A diagonal system with separate delayed components illustrates why counting the full determinant can overstate the answer.

Take $A=\operatorname{diag}(-1,-2)$. With $B=I$ the two factors are $(X+1)T-1$ and $(X+2)T-1$, each level one. Instead let $B$ swap the two coordinates. The determinant becomes $(X+1)(X+2)T^2-1$, irreducible since $1/((X+1)(X+2))$ has simple poles and cannot be a square. The resulting equation has a root in $(-1,0)$ by a sign change, and every root has exact level two. This exhibits a change in the formulas needed for the modes when only the delayed coupling changes.

## 3. The blackbody width as a function

Hold $d\ge2$ and $\eta\ne0$ fixed as in the [Planck note](README.md). Let the fraction of peak height $t$ vary in $(0,1)$. The two branches $y_-(t)<p<y_+(t)$ satisfy

$$
 e^y=\eta+\frac{y^d}{tH},\qquad H=f_{d,\eta}(p).
$$

Both are nonconstant and the polynomial has $d$ simple roots. A relation would require a translation preserving this finite set, hence coincident branches. The counting result gives exactly two level-$d$ solves for each of $(y_+-y_-)/p$ and $p(1/y_- -1/y_+)$. This conclusion for variable $t$ uses Ax alone, even with the peak values supplied. In particular the level is three in the frequency profile and five in the wavelength profile.

At a fixed algebraic fraction use the [earlier joint independence proof](README.md#2-independence-before-allowing-further-operations) with the peaks as auxiliary arguments. It follows that computing both relative half-maximum widths together requires four distinct solves above level one, two of them at level at least five. Computing the peaks by ordinary Lambert $W$ and taking the four crossings attains the bound. The result counts one selected solution per call.

## 4. Spectral geometry and waves

For a [three-dimensional ball with Dirichlet boundary](https://www.math.toronto.edu/courses/apm346h1/20159/PDE-textbook/Chapter8/S8.1.html), the radial factor at angular order $d$ is the spherical Bessel function $j_d$. In the unit ball with unit wave speed its positive zeros $x$ give angular frequencies. Put $Z=2ix$ and

$$
 A_d(Z)=\sum_{k=0}^d (-1)^k\frac{(d+k)!}{k!(d-k)!} Z^{d-k},
 \qquad B_d(Z)=(-1)^d A_d(-Z).
$$

Since $2j_d=h^{(1)}_d+h^{(2)}_d$, the [finite Hankel formulas](https://dlmf.nist.gov/10.49#E6) give

$$e^Z=(-1)^d B_d(Z)/A_d(Z).$$

Both polynomials are monic of degree $d$ with nonzero constant terms. The [Hankel Wronskian](https://dlmf.nist.gov/10.50#E1) gives $A_d B_d+A_d' B_d-A_d B_d'=Z^{2d}$ by substitution, with leading coefficient one. Thus neither polynomial has a multiple root and they share none, since a common or repeated root would have to be zero.

For $d\ge1$ each kernel has $d$ distinct finite zeros and $d$ distinct finite poles. The independence test for **numbers** forces matching degrees and $Z=\pm Z'$ with no translation. Since both lie on the positive imaginary axis, only the positive sign works, giving a duplicate. Hence, using complex Schanuel, all the positive frequencies across all orders $d\ge1$ are jointly algebraically independent over the field allowing level-zero solves. More generally the subfamily with $d>m$ is independent over the field allowing level-$m$ solves. Multiplying by $1/(2i)$ or squaring to get the eigenvalues preserves the conclusions. Each distinct frequency of order $d$ has exact level $d$.

This rules out exact rational resonances between distinct nonradial frequencies, even after adding rational multiples of $\pi$. It leaves the usual angular multiplicities and near resonances untouched. The radial case $d=0$ has frequencies $n\pi$, as required. The same kernels apply to positive zeros of $J_{d+1/2}$. In odd spatial dimension $N\ge3$ the angular order $\ell$ corresponds to $d=\ell+(N-3)/2$ via separation of variables.

[Binyamini, Kiro, Kozma and Pila, Proposition 8.2](https://arxiv.org/pdf/2610.28477#page=26) already give the fixed-order Schanuel argument for positive Bessel zeros using pole comparison. The proposed extension concerns simultaneous orders, a larger coefficient field and the lower bound on the number of solves.

## 5. Two ways to combine the areas

**Independence across models.** In the numerical setting take the union of the Erlang quantiles, the delay roots for rates $1,\dots,d$ and the transformed Bessel frequencies, restricting all three families to $d\ge2$. Use algebraic parameters and omit repeats and zero as above. The same independence test works across families. Only the Bessel family has both finite zeros and finite poles. To confuse the Erlang and delay families one would need a reflection identifying the zeros of $E_d$ with real poles. But the first two coefficients below the leading term of $d! E_d$ are $d$ and $d(d-1)$. Newton's identities give $\sum_\alpha(\alpha+1)^2=-d(d-1)<0$ over its roots, so at least one root is nonreal. Consequently the union is algebraically independent even over the field allowing level-one solves.

**Shape can beat degree.** The level-two Erlang quantile needs roots at $-1\pm i$ in its defining polynomial. The proof in [SOLVES.md](SOLVES.md) requires some step to contain an affine image of that pair with nonzero rational scale. Their difference must be a nonzero rational multiple of $2i$. Thus for numbers no collection of solves whose two end polynomials each have only real roots, even of unbounded degree, can produce this quantile. One may even allow arbitrary level-one solves in addition, or allow the roots of each end polynomial to lie on its own horizontal line. In particular the distinct real delay rates cannot substitute for the two required complex roots. This restriction is on the actual equation at each step. Complex changes of variable that alter the end roots have to be counted in the transformed equation.

## What to investigate next

1. **Sharp complexity when several branches are returned at once.** The single-solution rule is essential. A solver allowed to return both real crossings in one call immediately halves the width cost. For a solver returning at most $k$ branches, count collisions between their defining equations and test when simultaneous recovery is possible.
2. **Incommensurable delays.** Integer multiples of a common delay reduce to $P(x,e^x)=0$ after rescaling. Two irrationally related delays generally introduce two independent exponential coordinates. A single equation no longer supplies the one-coordinate algebraicity used in the proof. A possible replacement studies divisors on a higher-dimensional variety.
3. **Even-dimensional balls.** The finite Hankel expansion used here is specific to half-integer Bessel order. Integer order requires different input, such as the functional Bessel results in [Counting Bessel zeros](https://arxiv.org/abs/2610.28477). The present proof gives no numerical theorem there.

## Evidence and prior work

[Jaoui and Kirby, `5.4](https://arxiv.org/pdf/2510.26248#page=44) treat algebraic independence of distinct Lambert and Kepler branches over $\mathbb C(t)$. [Mező and Baricz](https://arxiv.org/abs/1408.3999) study generalized Lambert functions. These comparisons motivate testing exact formulas with arbitrary nesting. The count concerns the operations explicitly defined here. It supplies no lower bound for approximate inversion, special functions admitted as primitives, or computational running time.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
