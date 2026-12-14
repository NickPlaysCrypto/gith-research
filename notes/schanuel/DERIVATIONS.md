# Two parameters are necessary in one scalar exponential equation

12 December 2026 · [Formula model and original proof](ARITY.md) · [Lean coverage](LEAN.md) · Comparison with prior work

**Result in the stated model.** Let $a,s$ vary independently, with $as\ne0$. On every regular analytic branch of

$$
                         x e^x=s(x-a),
$$

the minimum over finite formulas of the largest normalized coefficient Jacobian rank of a single implicit call is **two**. The direct call attains it with exponential degree one. In particular, arbitrary finite nesting of calls with one scalar input cannot give the branch, even with free algebraic operations, exp and log.

The proof below uses [Ax's differential theorem, Theorem 8.9](https://remijaoui.github.io/assets/pdf/Ax-Schanuel.pdf#page=5). It makes no assumption about numerical Schanuel. It gives a second proof of the general coefficient recovery step without a resultant. The analytic reduction in Section 1 is written mathematics. Lean checks the finite-dimensional argument and differential algebra under explicit hypotheses. This draft has not been independently refereed.

### What counts as a call

Work locally over $\mathbb C$ at a generic regular point. Each implicit call returns one chosen analytic germ $w$ satisfying $G(w,e^w)=0$, for a nonzero polynomial with coefficients from earlier computations. Divide all scalar coefficients by any one nonzero coefficient. The generic Jacobian rank of the resulting vector is the cost of this call. Scaling the equation cannot change the cost. Every intermediate call is counted. For a library whose coefficients are differentiable functions of one scalar input, all rows of this Jacobian are proportional to that input's gradient by the chain rule.

This model allows algebraic functions of several available arguments. It excludes arbitrary analytic oracles, systems returning several unknowns simultaneously, limits and approximation methods. The conclusion concerns the information needed by one equation. The output itself is scalar.

## 1. Finding the necessary call

Let $L$ be the ambient field of meromorphic germs. Work on a common regular chart for the finitely many branches needed, shrinking or moving the chart when necessary. Let $F_0$ be the relative algebraic closure of $\mathbb C(a,s)$ in $L$. For each operation producing an exponential pair $w_i,v_i=e^{w_i}$, adjoin both entries, taking the relative algebraic closure in $L$ again. Omit steps that do not enlarge the field. Call the resulting fields $F_0,\ldots,F_n$. Algebraic operations require no new step. For bookkeeping an ordinary exponential has equation $Z-w_i$ with known argument, and a logarithm has equation $V-v_i$ with known exponential. This convention does not charge either free operation.

**Dimension.** Each retained pair adds at most one transcendence degree, by its nonzero equation or its known coordinate. Write $\phi$ for the quotient by the additive subspace of constant germs, over $\mathbb Q$. Let $V_i$ consist of classes $\phi(b)$ with $b,e^b\in F_i$ and $b$ holomorphic. These form a rational subspace. For a rational multiple the exponential is algebraic over the earlier field by clearing denominators, hence belongs to it. Including all complex constants makes this independent of the representative.

For any finite list independent modulo constants, the [generic-line argument](ARITY.md#1-ax-over-several-input-coordinates) and Ax bound the transcendence degree of the pairs over $\mathbb C(a,s)$ below by the list length. Thus

$$
                 \dim_{\mathbb Q} V_i
                 \ \le\ \operatorname{trdeg}_{F_0} F_i\ \le\ i.
$$

This proves finite dimensionality as well. Each retained $\phi(w_i)$ is in $V_{i+1}$ and outside $V_i$, since membership would put both entries in $F_i$. The dimensions must therefore be exactly $i$.

**Crossing.** The branch $x$ is nonconstant because $a,s$ are independent and the equation depends nontrivially on $a$. It is nonzero as a germ since $as\ne0$. If $x$ is algebraic over $F_i$, then $x\in F_i$ and $e^x=s(x-a)/x\in F_i$. Hence $\phi(x)\in V_i$. It starts outside $V_0$ and ends in $V_n$ for a formula producing $x$. At the first crossing, $x$ is transcendental over $F=F_i$. Both $\phi(x)$ and $\phi(w_i)$ generate the one-dimensional quotient $V_{i+1}/V_i$. Therefore

$$
                 w_i=q(x+c),\qquad q\in\mathbb Q^\times,\qquad c,e^c\in F.
$$

The constant ambiguity in $c$ is harmless. The linear quotient argument and extraction of $q,c$ are checked in [TowerRank.locate](../../formal/schanuel-spectra/TowerRank.lean#L67). Its hypotheses use only the subspace bound and the membership implications above.

**Differentiation stays in the earlier field.** Each $F_i$ is stable under both coordinate derivatives. This holds initially by characteristic-zero algebraic differentiation. At a retained step let $T=\partial_Z+V\partial_V$ on the polynomial ring with earlier coefficients held fixed. For some $j\ge0$, $H=T^j G$ vanishes at the pair and $(TH)(w_i,v_i)\ne0$ as a germ. Indeed, specialize the earlier coefficients at a regular point where one is nonzero. The entire function $G(z,e^z)$ with those coefficients is nonzero. Along the positive real axis its highest exponential power dominates after division by that power and the leading power of $z$. A zero has finite order. Consequently not all iterates vanish as germs, and taking the first nonvanishing one gives the required $j$.

For a coordinate derivative $\partial$, write $\partial_{\rm coeff}$ for its action on the coefficients only. Differentiating the relation for $H$ gives

$$
       \partial w_i =
        -\frac{(\partial_{\rm coeff}H)(w_i,v_i)}{(TH)(w_i,v_i)},
       \qquad \partial v_i=v_i\partial w_i .
$$

Both derivatives lie in $F_i(w_i,v_i)$. Stability passes to the relative algebraic closure by differentiating separable minimal polynomials. This handles a repeated factor such as $G^2$, where differentiating the original equation once would give no information.

## 2. A direction invisible to the call

Let $D=r\partial_a+t\partial_s$ with $r,t\in F$. Suppose $D$ kills every normalized coefficient of the chosen call. Then $Dw_i=0$ by the preceding calculation, since all coefficients of $T^jG$ are also killed. Put $w=w_i$ and $v=v_i$. Lean uses a second argument which requires only differential algebra at this step.

If $Dw\ne0$, set $B=(Dw)^{-1}D$ and view it as a linear operator over the integers. For any coefficient $b$ killed by $D$,

$$
                  (B-i)(b w^j v^i)= j b w^{j-1}v^i
$$

with zero on the right at $j=0$. Thus the terms $G_i(w)v^i$ belong to generalized eigenspaces for distinct eigenvalues $i$. Their sum is zero, so each vanishes. As $v\ne0$ and $w$ is transcendental over $F$, this contradicts $G\ne0$. See [Directional.frozen_solution](../../formal/schanuel-spectra/Directional.lean#L60).

## 3. The two-parameter computation

Now $D(x+c)=0$, hence $Dx=-Dc$. Differentiate $xe^x=s(x-a)$, multiply by $x$ and use the original equation. Up to a common sign the result is

$$
            (s\,Dc+Ds)x(x-a)-s\,Da\,x-sa\,Dc=0.
$$

All coefficients lie in $F$. Since $x$ is transcendental over $F$, this is a polynomial identity in an indeterminate $X$. Evaluating at $X=0$ gives $Dc=0$, evaluating at $X=a$ gives $Da=0$, and the leading coefficient then gives $Ds=0$. Thus $r=t=0$. The evaluation concerns a polynomial identity and does not assert that $0$ or $a$ solves the original equation.

The coefficient Jacobian has trivial kernel over $F$, so a two-by-two minor is nonzero. Such a minor remains nonzero in the ambient field. Neither bookkeeping equation for exp or log can supply it, since each has only one possibly varying coefficient. This proves necessity for an actual implicit call. Conversely the equation $ZV-sZ+sa=0$ is normalized. The rows for $sa,-s$ have determinant $-s$ in the columns $a,s$. This proves sharpness.

The [finite sequence theorem](../../formal/schanuel-spectra/TowerRank.lean#L97) derives the existence of a nonzero minor. [MovingPole.lean](../../formal/schanuel-spectra/MovingPole.lean#L121) checks the direct equation, its degree, normalization, determinant and the contradiction with a one-input differential factorization.

**Boundary checks.** At $a=0$ the equation factors as $x(e^x-s)=0$, and at $s=0$ it forces $x=0$. Holding one input fixed gives a direct call with at most one varying parameter. These are precise reasons for the hypotheses.

## 4. General recovery without a resultant

Use the hypotheses and notation of the [general minimum theorem](ARITY.md#theorem), with any finite number of input coordinates. The same argument for $V_i$ works. If $x$ is algebraic over $F_i$, then $e^x$ is also algebraic there because the coefficients of $P$ in the exponential variable have no common root. The earlier field includes the finite algebraic data used for $P$ and the chosen root $\alpha$. At the crossing write

$$
      z=x+c,\qquad u=e^z,\qquad w=qz,\qquad
      Q(Z,U)\ \doteq\ P(Z-c,e^{-c}U).
$$

Normalize $Q$ by setting one nonzero scalar coefficient to 1. Absolute irreducibility of $P$ over the algebraically closed base and invertibility of the change of variables give irreducibility of $Q$ over $F$. Also $z$ is transcendental over $F$.

Take any $F$-linear combination $D$ of the coordinate derivatives annihilating the normalized coefficients of $G$. By Section 2, $Dw=0$, whence $Dz=Du=0$. Differentiate $Q(z,u)=0$ to get

$$
                        (D_{\rm coeff}Q)(z,u)=0.
$$

**Divisibility.** Every polynomial vanishing at $(z,u)$ is divisible by $Q$. Over $F(Z)$ this follows by irreducibility and evaluation at the transcendental $z$. Gauss's lemma descends divisibility to $F[Z,U]$. In particular $D_{\rm coeff}Q=QH$. If this product is nonzero then its degree in $U$ cannot exceed that of $Q$, forcing $H\in F[Z]$. Looking at a nonzero coefficient of $U^i$ shows that its degree in $Z$ also cannot increase, forcing $H\in F$. The normalized scalar entry has derivative zero, so $H=0$ after all. Lean checks [divisibility](../../formal/schanuel-spectra/Recovery.lean#L21) and [normalization](../../formal/schanuel-spectra/Recovery.lean#L64).

**Translation to the prescribed root.** Set $\delta=\alpha+c$. It is a root of a nonzero row of $Q$. Since that row has constant coefficients for $D$, $D\delta=0$ in characteristic zero. For a multiple root apply this argument to the first formal derivative of the row for which the root becomes simple, allowing derivative order zero. Then $D(e^\delta)=0$ as well. Consequently all coefficients of

$$
               Q(Z+\delta,e^\delta V)\ \doteq\ P_\alpha(Z,V)
$$

are killed by $D$, and so are their normalized ratios. The exponential $e^\delta$ need only lie in the ambient field. [Recovery.recover_direction](../../formal/schanuel-spectra/Recovery.lean#L155) allows exactly that.

**From directions to rank.** The call Jacobian has entries in $F$. Row reduction gives a basis of its kernel over $F$ which remains a basis after extending scalars to $L$. The conclusion for the directions just tested therefore implies containment of the row spans over $L$, namely $d[P_\alpha]\subseteq d[G]$. This avoids assuming the earlier field contains $e^\alpha$. The [degree argument](ARITY.md#a-second-exact-minimum-for-the-same-call) uses this same crossing, so the two bounds still hold for a single call.

## 5. Verification boundary

The Lean files use derivations satisfying the displayed derivative equations for the given pairs. They do not posit a global exponential function on an arbitrary field. The theorem [TowerRank.tower_rank_two](../../formal/schanuel-spectra/TowerRank.lean#L97) explicitly assumes the dimension bound, membership conditions on $V_i,F_i$, compatible coordinate derivations, the target equation and the step equations. It derives the crossing, the affine relation and the Jacobian minor. It does not assume the rank of any step. To use it on actual formulas, supply the normalized representatives at each step.

The construction of those data from meromorphic germs, Ax's inequality itself, and the interpretation of one-parameter analytic input maps via the chain rule remain written arguments. For a general curve the formalized part is the directional calculation given the transformed curve and first relation. Its application to every such formula, the row-span passage and the joint conclusion with the degree theorem remain on paper. See [audit instructions](LEAN.md#local-replay).

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
