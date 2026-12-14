# How many parameters must one implicit equation use?

12 December 2026 · Research draft · [Scientific applications and fixed values](SCIENCE.md) · [Earlier counting argument](SOLVES.md)

One equation with a moving zero and pole may need two independent inputs even though each end coefficient is linear. For example, on any regular branch of

$$
                 x e^x=s(x-a),\qquad as\ne 0,
$$

with $a,s$ varying independently, **some single implicit step must have coefficient Jacobian of rank two**. This holds for arbitrarily long finite formulas with unrestricted algebraic operations, exponentials, logarithms and implicit steps of arbitrary polynomial degree. It rules out nested one-parameter calls in the model below. It also gives an exact hierarchy for every number of inputs.

The proof uses Ax's differential theorem. No numerical Schanuel assumption enters this file. The [derivation proof](DERIVATIONS.md) gives a second argument for the example and for coefficient recovery without a resultant. [Lean](LEAN.md) proves a rank-two minor for finite sequences satisfying explicit dimension and field hypotheses, as well as the general directional calculation, the degree comparison at a power relation and the normalized group coefficient map. The analytic interpretation and full general theorem remain on paper. The prior-art comparison leaves priority open.

## Exact model

Work locally at a generic regular point with complex input coordinates $t=(t_1,\ldots,t_m)$, allowing complex constants. The base $D$ is the algebraic closure of $\mathbb C(t)$. Use analytic branches of all quantities, with meromorphic germs for field operations. Field-theoretic algebraic closures are taken inside a fixed ambient algebraic closure. When necessary move to a smaller regular chart for finitely many algebraic branches.

Allow field operations, algebraic functions of available arguments, exp and log. A solve chooses one germ $w$ with $G(w,e^w)=0$, for a nonzero polynomial $G(Z,V)$ over the field already computed. Take positive $V$ degree and strip any common power of $V$. Every coefficient must already be available before that call.

Divide all scalar coefficients by any one nonzero coefficient, ignoring zero entries. Write $d[G]$ for the span of the ordinary differentials of these ratios over the meromorphic germ field and $r(G)=\dim d[G]$. This is the generic Jacobian rank of the projective coefficient vector. Changing the denominator leaves the span unchanged by the quotient rule. The cost of a formula is the largest $r(G)$ of its calls, or zero with no calls.

If the normalized coefficients of a call are locally analytic functions of $k$ scalar arguments, its rank is at most $k$ by the chain rule, even if its inputs depend on all parameters. Count any earlier solves needed to prepare its coefficients too. This includes fixed implicit libraries with elementary coefficient formulas. Arbitrary hidden analytic oracles, coupled systems, infinite limits, numerical iterations and approximation complexity are outside the claim. Rank measures independent local variation. It need not count the number of coefficients printed in a formula.

## Theorem

Let $P(X,T)=\sum p_i(X)T^i$ be irreducible over $D$, of positive degree in **both** variables, and let $x$ be a nonconstant analytic solution of $P(x,e^x)=0$. Choose a root $\alpha\in D$ of **any** positive-degree coefficient $p_i$. Define

$$
                P_\alpha(Z,V)=P(Z+\alpha,e^\alpha V).
$$

Then the least possible cost of an exact formula for $x$ equals $r(P_\alpha)$. In fact one call $G$ in every such formula satisfies $d[P_\alpha]\subseteq d[G]$. The rank is independent of the choice of root. The substitution is necessary because translating the unknown by an algebraic function is free.

**Upper bound.** Compute $\alpha,e^\alpha$ for free, solve the translated equation for $x-\alpha$, and add $\alpha$. Its constant term in the exponential variable is nonzero as a polynomial by irreducibility.

### 1. Ax over several input coordinates

If $z=(z_1,\ldots,z_l)$ are rationally independent modulo constant germs, then

$$
                 \operatorname{trdeg}_D D(z,e^z)\ge l. \tag{1}
$$

For a single variable this follows from [Ax's theorem, Theorem 8.9](https://remijaoui.github.io/assets/pdf/Ax-Schanuel.pdf#page=5), which gives at least $l+1$ over the constants when $l>0$. Adding the variable to the base loses at most one.

For several variables suppose the bound fails. Each $l$-element subset of the $2l$ entries has a nontrivial polynomial relation over $\mathbb C(t)$ since algebraic extension of the base preserves transcendence degree. Clear denominators. Choose a regular point where for each relation one chosen nonzero coefficient stays nonzero and every nonzero rational combination of the $z_i$ has nonzero gradient. The excluded sets are countably many proper analytic sets, so such a point exists by Baire. Choose a line through it avoiding all corresponding tangent hyperplanes. The restrictions retain their rational independence modulo constants, while every chosen relation remains nontrivial over the one line parameter. This contradicts the one-variable bound. The case $l=0$ is immediate.

### 2. The first step involving the target

Keep a list $B$ of earlier exponential arguments, initially empty. Until the step described below, $B,x$ are rationally independent modulo constants, $F=\operatorname{acl}(D(B,e^B))$ contains all previous outputs, $\operatorname{trdeg}_D F=|B|$ and $x$ is transcendental over $F$. Initially (1) and $P$ give this, since $e^x$ is algebraic over $D(x)$. The coefficients of $P$ have no common root by irreducibility.

Every new exponential pair $(w,e^w)$ adds at most one transcendence degree over $F$ by the step equation or a known entry. If $w$ is independent of $B,x$ modulo constants, append it to $B$. Applying (1) to the entire list forces the upper bound $|B|+2$ with the old length, preserving the invariants. If $w$ is in the rational span of $B$ modulo constants, both entries already belong to $F$ by clearing denominators. Algebraic steps stay inside $F$.

To produce $x$ there must therefore be a first pair satisfying
$$
 w=q x+b,\qquad q=k/N\in\mathbb Q^\times,\quad N>0,
 \qquad b\in\mathbb Q B+\mathbb C.
$$
Both $b,e^b$ belong to $F$. Here $\mathbb Q B$ denotes the rational span. The point $(x,e^x)$ has exactly the polynomial relations generated by $P$ over $F$. Indeed $P$ stays irreducible over extensions of the algebraically closed field $D$, and $x$ is transcendental over $F$. In particular $e^x$ is transcendental over $F$, since $P$ involves $X$. Thus neither $w$ nor $e^w$ is in $F$ and this step must be a solve $G$.

### 3. Recover the normalized coefficients from a factor

Alternatively, [differentiate the normalized curve](DERIVATIONS.md#4-general-recovery-without-a-resultant) at the first dependence. The following gives the original elimination argument.

Scale $G$ to normalize a coefficient and let $E\subseteq F$ be generated over $\mathbb C$ by the resulting coefficients. Put $c=b/q$, so $w=q(x+c)$. Form
$$
 H(Z,U)=\operatorname{Res}_V\big(G(qZ,V),\
        U^{\max(-k,0)}V^N-U^{\max(k,0)}\big)\in E[Z,U].
$$

This is nonzero. A root of $G(qZ,V)$ is algebraic over $E(Z)$, whereas a solution of $V^N=U^k$ is transcendental over that field for indeterminate $U$. At $Z=x+c,\ U=e^{x+c}$ the two polynomials have the common root $e^w$. Hence $P(X,T)$ divides $H(X+c,e^c T)$ over $F$.

Factor $H$ over the algebraic closure of $E$ inside $F$. Its irreducible factors stay irreducible over $F$. Translation and nonzero scaling are polynomial automorphisms, so for one factor $Q$,
$$
                 P(X,T)\ \doteq\ Q(X+c,e^c T)
$$
where $\doteq$ allows a nonzero scalar. In particular $\delta=\alpha+c$ is a root of a nonzero positive-degree coefficient of $Q$, so $\delta$ is algebraic over $E$. Now
$$
                  P_\alpha(Z,V)\ \doteq\ Q(Z+\delta,e^\delta V).
$$

Ordinary differentials of germs algebraic over $E$ lie in $d[G]$ by implicit differentiation of separable minimal polynomials. This applies to $\delta$ and the coefficients of $Q$ on a common regular chart. Also $d(e^\delta)=e^\delta d\delta$. After scalar normalization all coefficient differentials of $P_\alpha$ therefore lie in $d[G]$. This proves the lower bound. Since the reasoning works for each choice of $\alpha$, all choices give the same minimum. In fact their differential spans agree by using each translated upper bound in turn.

## Exact hierarchy and controls

Take $a_1=0$, distinct shifts $a_j$, and fixed nonzero integers $m_j$. Use independent inputs $s,a_2,\ldots,a_n$ with $s\ne0$.
$$
                  e^x=s\prod_{j=1}^n(x-a_j)^{m_j}.
$$
After clearing denominators the polynomial is irreducible by coprimality and linearity in the exponential. Choose $\alpha=0$. The ratio of the two leading scalar coefficients recovers $-s$, and the $a_j$ are algebraic over the normalized coefficients as polynomial roots. The differential span thus contains $ds,da_2,\ldots,da_n$. Every regular branch has minimum rank **exactly $n$**. The branch varies with $s$. Multiplicities do not affect the bound. Branches exist locally by choosing a nonexceptional $x$ and solving for $s$, avoiding the finitely many critical points in $x$ for fixed shifts.

* Varying $a$ and $s$ in $x e^x=s(x-a)$ requires rank two. A single call to $w e^w+r w=v$ with $(r,v)=(-s,-sa)$ suffices. Fix either parameter and the rank drops to one on a nonconstant branch.
* For $e^x=s(x-u)^d$ with $d>0$, translation gives $e^z=s e^{-u}z^d$. Only one parameter survives. Counting the raw inputs would give a false lower bound.
* Even an interior coefficient can carry the obstruction. For $w-\epsilon\sin w=b$ put $x=iw$. The polynomial $\epsilon T^2-2(X-ib)T-\epsilon$ is irreducible for $\epsilon\ne0$ by linearity in $X$ and coprimality. Translate by $ib$. The normalized coefficients recover $\epsilon e^{ib}$ and $\epsilon e^{-ib}$, with independent differentials for independent $b,\epsilon$. Both end coefficients have zero finite roots, yet rank two is necessary.

The last example explains why the earlier root count and this parameter bound answer different questions. The result concerns a restricted class of scalar implicit equations. It makes no claim about general superpositions of arbitrary continuous or analytic functions.

## A second exact minimum for the same call

Let $d=\deg_T P$ and $g=\gcd\{i>0:p_i\ne0\}$. Count the degree in the exponential variable after stripping any monomial power of that variable. Then **the same call** $G$ has exponential degree at least $d/g$. The minimum $d/g$ and the minimum coefficient rank are attained together.

Indeed, at the first dependence in Step 2 take $K=F(x)$ and $u=e^x,\ v=e^w$. The minimal polynomial of $u$ over $K$ has degree $d$ by Gauss's lemma. Also $v^N=e^{Nb}u^k$. Extend each embedding of $K(u)$ over $K$ to $K(u,v)$ in an algebraic closure. If two of the $d$ distinct images $u_i,u_j$ correspond to the same image of $v$, their ratio $\zeta$ is a root of unity. Then $P(x,T)$ and $P(x,\zeta T)$ share a root and are irreducible over $K$. Their constant terms agree and are nonzero, so they coincide. Thus $\zeta^g=1$. Each image of $v$ accounts for at most $g$ images of $u$. All images of $v$ are roots of $G(qx+b,V)$ over $K$, which is nonzero since $x$ is transcendental over $F$. This proves the bound.

For the upper bound write $P_\alpha(Z,V)=Q_0(Z,V^g)$. Solve $Q_0(w/g,e^w)=0$ for $w=g(x-\alpha)$. The rational rescaling and reindexing preserve the normalized coefficient rank. They also preserve the count of distinct roots at either end, so this one solve attains the [earlier bound](SOLVES.md) as well.

For example $e^{6x}=t x$ with variable $t$ has minimum exponential degree one. A polynomial with nonzero coefficients at every exponent from zero to $d$ has minimum $d$ under the theorem's hypotheses. In particular the Kepler example above requires degree two even when only the mean anomaly varies and the nonzero eccentricity is fixed. This bound concerns degree in $e^w$, with no restriction on degree in $w$.

## Prior work to compare

[Ax, *On Schanuel's conjectures*](https://doi.org/10.2307/1970774) supplies the transcendence inequality. [Jaoui and Kirby, §5.4](https://arxiv.org/pdf/2510.26248#page=44) study algebraic independence of distinct branches for Lambert and Kepler equations. [Mező and Baricz, §3.2](https://arxiv.org/pdf/1408.3999#page=6) give the two-parameter inverse used above. The proposed contribution here is the exact minimum across finite nested formulas. A search for related work on implicit functions, arity and generalized Lambert inverses did not settle priority.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
