# Counting implicit solves in an exact formula

12 December 2026 · Research draft. [Applications and checks](TRANSFERS.md) · [Earlier width calculation](README.md).

**One scalar output can require many implicit solves.** For example, the difference of two upper-tail quantiles of the same Erlang law at probabilities $t$ and $t/2$ requires two separate solves in the model below. Even one equation of arbitrarily high degree cannot replace them if the other steps have lower level. The proof for functions uses Ax's differential theorem. For fixed numbers we use complex Schanuel. Neither the deduction nor its novelty has been independently verified.

## Model

A finite formula starts with a base field. Arithmetic, adjoining algebraic elements, exponentiation and logarithms are free. A solve chooses **one** solution $w$ of

$$
 G(w,e^w)=0,\qquad G(Z,T)=\sum_{i=0}^s g_i(Z)T^i,
 \qquad s\ge1,\quad g_0 g_s\ne 0.
$$

The $g_i$ are polynomials over the field available before the step. Define $h(G)$ as the larger of the numbers of distinct finite roots of $g_0,g_s$ in an algebraic closure. Count roots in $Z$, ignoring multiplicity. Intermediate coefficients are unrestricted. A threshold $m$ allows any number of solves with $h\le m$ for free. A solve with $h>m$ costs one. Reuse of an output costs nothing.

This counts single choices of branches. It does not count numerical iterations, root-finding accuracy, bit operations, or an oracle returning all branches or solving simultaneous systems. The rule is deliberately generous with algebraic operations. It includes ordinary Lambert $W$ at level one by $w e^w=c$ for $c\ne0$. Even an inverse of Kepler's equation $v-\epsilon\sin v=b$ with nonzero eccentricity is available at level zero. With $w=iv$ the equation is $\epsilon T^2-2(w-ib)T-\epsilon=0$ at $T=e^w$.

### Two settings

| | Base $D$ | Arguments independent over $\mathbb Q$ modulo | Input theorem |
|---|---|---|---|
| Numbers | $\overline{\mathbb Q}$ | $\{0\}$ | [Complex Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L151-L164) |
| Functions | $\mathbb C(t)^{\rm alg}$ | constant germs $\mathbb C$ | [Ax's theorem, stated as Theorem 8.9](https://remijaoui.github.io/assets/pdf/Ax-Schanuel.pdf#page=5) |

For functions work locally at a common regular point of the analytic branches. Use meromorphic germs, taking field-theoretic algebraic closures in an ambient algebraic closure. Use exponential pairs only when the indicated germs exist. All complex constants are free. Thus the function statement by itself cannot prove transcendence at one chosen input.

In either setting a list $Z$ of $n$ independent arguments satisfies

$$
 \operatorname{trdeg}_D D(Z,e^Z)\ge n. \tag{1}
$$

For functions with $n>0$, Ax gives at least $n+1$ over $\mathbb C$, and adjoining the one parameter to the base loses at most one. The differential hypothesis holds because $(e^z)'/e^z=z'$. For $n=0$ the assertion is immediate. All dimensions in the proof use this convention on independence.

## A lower bound that counts separate solves

Allow initial auxiliary arguments $B$ with independent entries and $\operatorname{trdeg}_D D(B,e^B)=|B|$. Write $F_0$ for the algebraic closure of $D(B,e^B)$ and grant it for free. Usually $B$ is empty. For the fixed Planck applications $B$ consists of the relevant peak positions.

Suppose $B,Y$ are jointly independent in the indicated sense, with $Y=(y_1,\ldots,y_r)$. For each $j$ assume

$$
 P_j(y_j,e^{y_j})=0,\qquad P_j\in F_0[X,T]
$$

where $P_j$ is irreducible with positive $T$ degree, nonzero constant coefficient in $T$, and $d_j=h(P_j)>0$. By (1), $Y$ is algebraically independent over $F_0$. Indeed $e^{y_j}$ is algebraic over $F_0(y_j)$ since the coefficients of an irreducible polynomial of positive $T$ degree cannot vanish simultaneously.

**Claim.** If a formula produces a rational function of $Y$ over $F_0$ which depends essentially on every $y_j$, there is an injection from the targets to the solve steps. Each target $j$ needs its own step $G$ with $h(G)\ge d_j$. Equivalently there are at least $\#\{j:d_j>m\}$ solves above each threshold $m$. Computing all $y_j$ directly and evaluating the rational function attains all the bounds at once. The same proof covers a list of outputs using all the coordinates between them. Essential dependence means the formal rational function is outside the subfield omitting that variable.

### Proof

Process the actual formula in order. Keep a list $B$ as above and write $F$ for the algebraic closure of $D(B,e^B)$. It contains all quantities produced so far. Keep the unassigned targets $Y'$ independent over $F$ in the algebraic sense, with $B,Y'$ still jointly rationally independent modulo the prescribed constants. Previously assigned targets lie in $F$.

An algebraic operation stays inside $F$. For each other step take its pair $(w,e^w)$. The pair adds at most one transcendence degree, since one entry is already known for exp and log, and an implicit equation holds for a solve.

* If $w$ is independent of $B,Y'$, append $w$ to $B$. Equation (1) applied to the whole enlarged list attains the upper bound $|B|+1+|Y'|$ with the old length of $B$. This forces the invariants, since the exponentials of the targets are algebraic over their coordinates and $F$.
* If $w$ is in the rational span of $B$ modulo the permitted constants, both entries are in $F$ by clearing denominators and taking algebraic roots.
* In the remaining case, let $J$ index the surviving targets. There is a relation
  $$
  Nw=\gamma+\sum_i n_i B_i+\sum_{j\in J} k_j y_j,
  $$
  with integer coefficients, $N>0$, some $k_j\ne0$, and $\gamma=0$ for numbers or constant for functions.

Fix such a $j$. Set $x=y_j$, $u=e^x$, and let $L$ be the algebraic closure of $F$ with the other unassigned targets adjoined. Then $w=ax+b$ with $a=k_j/N\in\mathbb Q^\times$ and $b\in L$, and $(e^w)^N=C u^{k_j}$ with $C\in L^\times$. The other target exponentials are in $L$. The element $x$ is transcendental over $L$. The relation $P_j$ remains irreducible over $L$ since $F_0$ is algebraically closed. It generates the full ideal of relations of $(x,u)$ over $L$ by Gauss's lemma applied over $L(X)$. The element $u$ is not in $L$, as that would give a constant exponential coordinate on the curve and $d_j=0$. Hence neither $w$ nor $e^w$ is in $F$, excluding free exp and log.

Choose $U=u$ or $u^{-1}$ so that the polynomial for $(x,U)$ has $d_j$ distinct roots of its constant coefficient, reversing $P_j$ in $T$ when needed. Reversal preserves irreducibility by localization at $T$ since both end coefficients are nonzero. Choose $v=e^w$ or $e^{-w}$ so

$$
 v^N=C' U^{|k_j|},\qquad C'\in L^\times .
$$

Reverse the **step** polynomial $G$ if $v=e^{-w}$. Its resulting constant coefficient $g$ is a nonzero polynomial over **$F$**.

For each root $\alpha\in F_0$ of the chosen target coefficient, $(\alpha,0)$ defines a maximal ideal of $L[x,U]$. Lift it to a prime of $L[x,U,v]$ by lying over, using the monic equation for $v$. The prime contains $v$ because it contains $v^N$. The equation for the step now gives $g(a\alpha+b)=0$ by contraction.

The $d_j$ images are distinct, proving $h(G)\ge d_j$. The decisive extra observation is that **even one image forces $b\in F$**, since $F$ is algebraically closed and contains $a,\alpha$ and the coefficients of $g$. The displayed rational relation and independence of the other targets over $F$ force every other $k_\ell$ to be zero. A single step can therefore account for only this $j$.

Assign this step to $j$ and move $x$ from $Y'$ to $B$. This increases the transcendence degree of the accumulated field by exactly one since $x$ was transcendental over $F$ and $u$ is algebraic over $F(x)$. Both $w$ and $e^w$ are in the new field. Independence of the remaining targets survives the algebraic extension of $F(x)$.

At termination an output lying in $F$ cannot depend essentially on any surviving coordinate. Indeed the surviving coordinates are indeterminates over $F$, while the assigned ones were algebraically independent over $F_0$, so substituting the latter did not destroy essential dependence. This proves the claim.

### A finer test

The same proof requires the step to contain the target root configuration after a translation and a nonzero **rational** scaling, up to reversing the exponential coordinate. Thus differences of roots also constrain which equations can replace one another, even when the root counts agree. For the two sets of end roots one can run both sign choices using the same affine map. No converse based only on configurations is asserted.
