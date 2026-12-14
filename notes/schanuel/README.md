# Transcendence of the widths of Planck spectra

Research note · 12 December 2026 · Written deduction from complex Schanuel. Two algebraic lemmas for the widths checked in Lean. See the [separate Lean results for five model values, rank and degree](LEAN.md). The complete argument and priority have not been independently reviewed.

Further results for functions use [Ax’s theorem to count separate solves](SOLVES.md) and [determine minimum parameter rank and exponential degree](ARITY.md). See [applications to magnetism, optimization, chemistry and waves](SCIENCE.md).

The two dimensionless full widths at half maximum of a blackbody, each divided by its own peak coordinate, are

| Spectrum | Relative width | Certified decimal prefix |
| --- | --- | --- |
| Radiance per unit frequency | $W_\nu=(b_3-a_3)/p_3$ | 1.507780209194227891054390777006309905 |
| Radiance per unit wavelength | $W_\lambda=p_5(1/a_5-1/b_5)$ | 1.203766122035762485514681706252596931 |

**Claim.** These two numbers are algebraically independent, even over the field obtained from algebraic numbers by iterating algebraic functions, exponentials, logarithms and all branches of Lambert $W$. In particular, their sum, product, difference and ratio are transcendental. There is a different obstruction for each width, with a sharp threshold of three and five respectively in the class of equations defined below.

An [infinite family of ratios](INVERSES.md) starting at $1.448322675975496258\ldots$ is jointly algebraically independent with both widths over the same field. That note also gives a criterion for rational functions of an unknown appearing opposite an exponential.

For the first row put $x=h\nu/(kT)$ and for the second $x=hc/(\lambda kT)$. The respective profiles as functions of $x$ are proportional to $f_3$ and $f_5$ where

$$f_d(x)=\frac{x^d}{e^x-1},\qquad x>0.$$

See the [NRAO discussion of the two spectral densities](https://www.cv.nrao.edu/~sransom/web/Ch2.html). Write $p_d$ for the maximizer and $a_d<p_d<b_d$ for the two half-height points. In wavelength units the endpoints occur in reverse order, at multiples of $1/b_5$ and $1/a_5$. All dimensional factors cancel. The point of the calculation is that ordinary Lambert $W$ suffices for each peak, yet falls short for its relative width.

## The permitted operations

For an integer $m\ge 0$, let $K_m\subset\mathbb C$ consist of numbers obtainable in finitely many steps starting from $\overline{\mathbb Q}$. At each step allow field operations, arbitrary algebraic extensions inside $\mathbb C$, exp, any complex logarithm of a nonzero number, or any solution $z$ of

$$
 P(z,e^z)=0,\qquad P(Z,T)=\sum_{i=0}^s g_i(Z)T^i,\qquad s\ge 1.
$$

The polynomials $g_i$ have coefficients in the previous field. Both $g_0$ and $g_s$ must be nonzero polynomials, each with at most $m$ **distinct finite complex roots**. Multiplicities and all middle coefficients are unrestricted. The fields are nested and algebraically closed since any finite list of constructions can be concatenated.

Ordinary Lambert $W$ solves $ze^z=c$ and is available in $K_1$ (the value at zero is handled separately). For $e^z=R(z)$ the rule allows rational $R$ with up to $m$ distinct finite zeros and up to $m$ distinct finite poles. This includes many [generalized Lambert functions](https://arxiv.org/abs/1505.01555). Even $K_0$ permits implicit equations with nonconstant middle coefficients.

## The general result

Let $d\ge2$ be an integer, and let $\eta\le1$ be a nonzero real algebraic number. For $x>0$ define

$$
 f_{d,\eta}(x)=\frac{x^d}{e^x-\eta}.
$$

This includes $\eta=1$ above and the Fermi factor $\eta=-1$. For each real algebraic $0<r<1$, take **both** solutions $y^-<p<y^+$ of $f_{d,\eta}(y)=r f_{d,\eta}(p)$ where $p=p_{d,\eta}$ is the peak.

**Theorem using complex Schanuel.** For each $m\ge1$, the family of all these crossings with $d>m$, across both branches and all indicated $d,\eta,r$, is algebraically independent over $K_m$. Each crossing belongs to $K_d$. Every nonconstant rational function over $K_{d-1}$ of finitely many such crossings of the same degree $d$ lies in $K_d$ and is transcendental over $K_{d-1}$.

Thus $K_{d-1}\subsetneq K_d$ for every $d\ge2$. For the two widths, the peak coordinates in the formulas already belong to $K_1$. Each width is a nonconstant rational function of a separate pair of independent coordinates. Such functions on disjoint sets of indeterminates are algebraically independent, by successively viewing a polynomial relation as a polynomial in the last function over the field of the earlier variables. This proves the claim and the two sharp thresholds. They measure the permitted equations above, with arbitrarily many nested steps allowed.

## 1. Equations and existence

The derivative has the sign of $D(x)=d-x-d\eta e^{-x}$. For $\eta\le0$ it decreases strictly from a positive value to $-\infty$. For $0<\eta\le1$ it is strictly concave, starts nonnegative, is positive at $d-1$ because $e^{d-1}>d$, and tends to $-\infty$. Thus there is a unique positive peak and both crossings exist uniquely because the profile tends to zero at both ends. The equations reduce to

$$
 e^p=\frac{d\eta}{d-p},\qquad
 H=f_{d,\eta}(p)=\frac{p^{d-1}(d-p)}{\eta},\qquad
 e^y=\eta+\frac{y^d}{rH}.
 \tag{1}
$$

In particular $p\ne d$ and $p=d+W_0(-d\eta e^{-d})$ since $p>d-1$. The peak is in $K_1$, and the last equation puts each crossing in $K_d$. Its right side as a polynomial in $y$ has exactly $d$ distinct roots. The exclusions matter. At $r=1$ a crossing collapses to the peak, while at $\eta=0$ the polynomial has only one distinct root.

## 2. Independence before allowing further operations

We use only the [complex Schanuel bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L151-L164)

$$
 \operatorname{trdeg}_{\mathbb Q}\mathbb Q(z,e^z)\ \ge
 \dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{z_i\}.
 \tag{SC}
$$

Take a finite selection of crossings, including the distinct peak parameters once each. List peaks first, then crossings. Every exponential is rational in its argument and earlier coordinates over $\overline{\mathbb Q}$ by (1). Hence at every step rational linear independence implies algebraic independence by (SC). We rule out a first rational dependence. All predecessors are then algebraically independent, so exponentiating the proposed dependence after clearing denominators gives an **identity of rational functions** in those predecessors.

**A new peak.** Write it as $p=\sum q_i p_i$ and clear denominators with $N>0$. For any $q_i\ne0$, regard the identity

$$
 \left(\frac{d\eta}{d-\sum q_i p_i}\right)^N
 =\prod_i \left(\frac{d_i\eta_i}{d_i-p_i}\right)^{Nq_i}
$$

as a function of $p_i$. The left has a pole of order $N$. Thus $q_i=1$ and the pole locations agree, giving $d-\sum_{j\ne i}q_jp_j=d_i$. Independence forces all other coefficients zero and $d=d_i$. Equation (1) then gives $\eta=\eta_i$, a repeated peak parameter. The empty combination cannot equal a positive peak.

**A new crossing.** Write $y=L$ for the presumed rational linear combination of the previous coordinates. Write $G(X)=\eta+X^d/(rH)$. Then $G(L)^N$ equals the product of the previous exponential formulas to the corresponding integral powers.

* If a previous crossing $Z$ occurs with coefficient $q\ne0$, view the identity over the algebraic closure of the field in the other variables. The left is a polynomial in $Z$ with $d$ distinct roots, each of multiplicity $N$. The only factor on the right depending on $Z$ is $G_Z(Z)^{Nq}$, where $G_Z$ is its own polynomial from (1). Consequently $q>0$, $Nq=N$ and the degrees agree. Write $L=Z+B$. Comparison of the coefficient one below the top degree gives $B=0$ since $d\ge2$. Then $y=Z$ and the unpowered equations themselves give $G=G_Z$ by independence of $Z$ over the peak variables. Comparing constant and leading coefficients gives identical $\eta$ and $r$ and hence identical labels, since the two branches are distinct.
* Only peaks can remain. Any peak other than the one for $y$ would give $d$ distinct finite zeros on the left in that variable and just one finite zero or pole on the right. Thus $y=q p$ with $q>0$. Substitution in (1) gives
  $$
  \left(\eta\,\frac{d+(q^d/r-1)p}{d-p}\right)^N
    =\left(\frac{d\eta}{d-p}\right)^{Nq}.
  $$
  The numerator at $p=d$ is nonzero. The pole order forces $q=1$, impossible at a strict submaximum.

This proves joint algebraic independence of all the selected peaks and crossings over $\overline{\mathbb Q}$.

## 3. Why even nested implicit operations fail

Fix $m\ge1$ and a finite tuple $Y$ of crossings of degrees $d_j>m$. We show they stay independent over any finite construction in $K_m$. Begin with the list $B$ of their peaks. Maintain

1. $F$ is the algebraic closure inside $\mathbb C$ of $\mathbb Q(B,e^B)$, of transcendence degree $|B|$.
2. $Y$ is algebraically independent over $F$, and $B,Y$ together are rationally linearly independent.

Section 2 proves both initially. The current field is allowed to contain extra numbers, so beginning with these peaks is harmless. Algebraic steps cost nothing. To adjoin an exponential, a logarithm or an implicit solution, consider the graph pair $(w,e^w)$. In the first two cases one entry belongs to $F$. In the last case we have $P(w,e^w)=0$ with coefficients over $F$. Thus the pair costs at most one transcendence degree.

If $w$ is rationally independent of $B,Y$, append it to $B$ and enlarge $F$ accordingly. By (SC), the enlarged graph together with $Y,e^Y$ has transcendence degree at least $|B|+1+|Y|$ using the old length. The reverse bound holds because $e^Y\subset F(Y)$ and the new pair costs at most one. Equality forces both induction conditions.

If $w$ lies in the rational span of $B$ alone, both entries of the pair already belong to $F$. Otherwise a dependence has the form

$$
 Nw=\sum_i n_i B_i+\sum_j k_jY_j,\qquad N>0,\quad k_j\ne0\text{ for some }j,
$$

with integral coefficients. Fix this $j$, put $X=Y_j$, and take $L$ to be the algebraic closure of $F(Y_\ell:\ell\ne j)$ inside $\mathbb C$. Thus $X$ is transcendental over $L$ and $w=aX+b$ with $a=k_j/N\ne0$ and $b\in L$. Exponentiating gives

$$
 (e^w)^N=C\left(\eta_j+\frac{X^{d_j}}{r_j H_j}\right)^{k_j},\qquad C\in L^\times .
$$

Neither $w$ nor $e^w$ belongs to $F$, excluding exp and log steps. For an implicit step set $t=e^w$ if $k_j>0$, otherwise $t=e^{-w}$ and reverse the equation by replacing $P(Z,T)$ with $T^sP(Z,T^{-1})$. In either case

$$
 t^N=C'(X^{d_j}-c)^{|k_j|},\qquad C',c\in L^\times .
$$

The ring $A=L[X,t]$ is integral over the polynomial ring $L[X]$ by this monic equation. The implicit equation implies that $t$ divides $g(aX+b)$ in $A$, where $g$ is the original constant or leading coefficient, respectively.

For each of the $d_j$ distinct roots $u$ of $X^{d_j}-c$, take a prime of $A$ lying above $(X-u)$. It contains $t^N$, hence $t$, hence $g(aX+b)$. Contracting gives $g(au+b)=0$. These are $d_j$ distinct roots since $a\ne0$, contradicting the limit $m$. This is the step formalized in [RootCount.lean](../../formal/schanuel-spectra/RootCount.lean).

The induction covers any finite list of coefficients of an alleged relation over $K_m$, proving the theorem. The same argument gives $K_0\subsetneq K_1$ by starting with $B$ empty and a single peak as $Y$. Its exponential has one simple pole, so choose the sign of $w$ that makes $t^N$ a positive power of $X-d$ times a nonzero constant. The root bound is then one against zero.

## 4. Checks and scope

* The [December 12 release](https://github.com/openai/math/blob/main/history.md#december-12-2026) gives [the Lean theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) for rationally independent complex tuples. This form suffices here. [MIT's verification report](https://math.mit.edu/~drew/schanuel/) lists successful full-export checks including the default and paranoid kernels and Comparator. Its separate per-module replays were incomplete when consulted. I did not rebuild that proof.
* [Chow, Theorem 1, reporting Lin](https://arxiv.org/pdf/math/9805045#page=5) concerns single equations with algebraic coefficients and elementary numbers. Here the level equation contains the transcendental peak height, and the obstruction applies jointly over a field permitting implicit equations. A targeted search found no matching result on these widths or this hierarchy. This is a candidate extension. No priority claim is made.
* Run `python3 check_digits.py` here. The script checks the two peak brackets and all four crossings by rational arithmetic. For $e^x$ it sums through degree 120 and bounds the remaining positive tail by the first omitted term divided by $1-x/122$. It propagates both endpoints through the width formulas and checks agreement of their first 36 decimal places. These are truncations. No floating point approximation enters the certificate.
* [RootCount.lean](../../formal/schanuel-spectra/RootCount.lean) checks the prime contraction and the distinct-root lower bound under explicit integrality, injection and divisibility hypotheses. It does not formalize Schanuel, the tower induction or the analytic reduction. See the verification details.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
