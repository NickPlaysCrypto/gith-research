# One scalar equation across magnetism, optimization and chemistry

12 December 2026 · [Exact rank and degree theorem](ARITY.md) · [Counting proof](SOLVES.md) · Checks

**Main result for review.** With $d$ distinct groups, a weighted logistic intercept and a finite-field-distribution mean-field magnet have the same algebra. The exact minimum degree in the exponential of a single necessary solve is $d$. The minimum coefficient Jacobian rank for the full family is $2d$. A single solve attains both. These are bounds on finite exact formulas with algebraic operations, exp, log and scalar polynomial-exponential solves. They say nothing about numerical difficulty. The function arguments use Ax. A separate section discusses fixed numbers using complex Schanuel.

## 1. A weighted intercept and a magnet

Take positive weights $p_j$ summing to one, distinct real offsets $a_j$, $\lambda>0$, and a real center $b$. Minimize the strictly convex function
$$
 \frac{(x-b)^2}{2}+\lambda\sum_{j=1}^d p_j\log(1+e^{x-a_j}).
$$
This is a scalar proximal problem for a sum of shifted logistic losses. Adding the usual label terms $-y_j(x-a_j)$ inside the sum simply shifts $b$ by $\lambda\sum p_j y_j$. Write $\sigma(u)=1/(1+e^{-u})$. Stationarity gives
$$
                  x=b-\lambda\sum p_j\sigma(x-a_j).
$$
The residual has derivative $1+\lambda\sum p_j\sigma'(x-a_j)>0$ and runs from negative to positive infinity. This gives a unique simple root.

Put $m=\sum p_j\tanh((x-a_j)/2)$. Since $2\sigma(u)-1=\tanh(u/2)$, the exact conversion is
$$
 x=b-\lambda(1+m)/2,\qquad
 m=\sum p_j\tanh(Jm+h_j),\quad
 J=-\lambda/4,\quad h_j=(b-a_j)/2-\lambda/4.
$$
This is the signed mean-field fixed-point equation for a discrete distribution of fields. The convex case gives **negative feedback**. Positive ferromagnetic coupling has the same algebra and can have several solutions. We study regular branches, with no assertion that every solution is the stable physical state. For context see the [Curie–Weiss equation](https://www.epfl.ch/schools/ic/ipg/wp-content/uploads/2018/11/statphys.pdf#page=91), [a two-field version](https://emis.de/ft/42261#page=75), and [earlier use of the $r$-Lambert function for regularized logistic loss](https://opt-ml.org/papers/2020/paper_88.pdf#page=36).

### Exact proof for all group counts

For the magnet use $X=2Jm$, $T=e^X$, $r_j=e^{-2h_j}$, $J\ne0$. Use $J,r_j,p_1,\ldots,p_{d-1}$ as local parameters. Passing between the fields $h_j$ and $r_j$ takes only exp and log, with invertible local Jacobian. Define
$$
 A(T)=\prod_j(T+r_j),\qquad
 B(T)=\sum_j p_j r_j\prod_{\ell\ne j}(T+r_\ell).
$$
The magnet equation becomes
$$
              P(X,T)=(X-2J)A(T)+4J B(T)=0.
$$
At each $-r_j$ the value $B(-r_j)=p_j r_j A'(-r_j)$ is nonzero. Thus $A,B$ are coprime and $P$ is irreducible by primitivity and linearity in $X$. The end coefficients in $T$ are $A(0)(X+2J)$ and $X-2J$. Each has only one root, regardless of $d$. All powers from zero to $d$ occur since $A$ has positive coefficients. Hence the [degree theorem](ARITY.md) gives minimum $d$ for each nonconstant regular branch.

Translate by $\alpha=2J$ and divide by $e^{2Jd}$. The polynomial becomes
$$
                  Z\widetilde A(V)+4J\widetilde B(V)
$$
with $r_j$ replaced by $R_j=e^{-2J}r_j$. The coefficient of $ZV^d$ is one. Recover $4J$ by the ratio of the constant and linear coefficients in $Z$ at $V=0$. Recover the $R_j$ as negatives of the roots of $\widetilde A$ and then
$$
             p_j=\widetilde B(-R_j)/(R_j\widetilde A'(-R_j)).
$$
The root labels can be chosen locally because the roots are simple. Conversely these data specify the normalized equation. Thus the rank is $1+d+(d-1)=2d$. Varying one field moves any regular real branch, by implicit differentiation. For example $0<J<1$ gives a unique real solution by contraction.

For the logistic problem one can also work directly with $X=x,\ T=e^x,\ r_j=e^{a_j}$. The polynomial is $(X-b+\lambda)A(T)-\lambda B(T)$. Translation by $b-\lambda$ gives $Z\widetilde A-\lambda\widetilde B$ with $R_j=e^{a_j-b+\lambda}$. Again the recoverable parameters are $\lambda$, $d$ distinct $R_j$ and $d-1$ weights. The extra common shift of $b$ and all $a_j$ disappears. This proves the same rank and degree bounds.

| Logistic problem | Minimum rank | Minimum exponential degree |
|---|---:|---:|
| $d$ distinct offsets, all parameters free | $2d$ | $d$ |
| Same, with fixed positive weights | $d+1$ | $d$ |
| Only $b$ varies, all else fixed | $1$ | $d$ |
| All offsets coincide, one common offset, $\lambda,b$ free | $2$ | $1$ |

For the third row the original unshifted polynomial is over $\mathbb C(b)$ and $dx/db>0$. Coincident offsets add their weights before clearing denominators. For example, with three fixed distinct offsets no finite chain of solves of degree at most two in $e^w$ can produce $x(b)$, even when the degree in $w$ is unlimited. With a single offset, putting $z=x-b+\lambda$ gives $ze^z=-e^{a_1-b+\lambda}(z-\lambda)$, a two-input generalized Lambert equation.

### A direct determinant check

Write the translated polynomial as $Z\widetilde A+C$ where $C=s\widetilde B$ and $s=4J$ or $-\lambda$. The $2d$ coefficients of powers $0,\ldots,d-1$ in $\widetilde A,C$ have Jacobian determinant, up to sign, with respect to $R_1,\ldots,R_d,s,p_1,\ldots,p_{d-1}$ equal to
$$
          s^{d-1}\left(\prod_i R_i\right)
          \prod_{i<j}(R_i-R_j)^2.
$$
Indeed set $b_i=s p_i$, a change of determinant $\pm s^{d-1}$. In coordinates $(R,b)$ the Jacobian is block triangular. The diagonal blocks have columns given by the coefficients of $A_i=\prod_{j\ne i}(V+R_j)$ and of $R_i A_i$. Evaluating the first block at the $-R_j$ multiplies its determinant by a Vandermonde determinant and produces a diagonal matrix with entries $\prod_{j\ne i}(R_j-R_i)$. This proves the formula. It quantifies the loss of rank at a collision. The full-family calculation assumes nonzero weights. On a subfamily where a weight vanishes, cancel the corresponding unused factor first.

### Surface chemistry

The [Frumkin adsorption isotherm, Eq. 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5686271/) in one sign convention is
$$
                     K=\frac{\theta}{1-\theta}e^{-2a\theta}.
$$
Here $K$ is the activity factor, $0<\theta<1$ the coverage. Substitute $m=2\theta-1$. Then
$$
                   m=\tanh\!\left(\tfrac a2 m+\tfrac{a+\log K}{2}\right).
$$
Thus $a,K$ varying independently give rank two and degree one for regular branches with $a\ne0$. At $a=0$ the isotherm reduces to $\theta=K/(1+K)$. The same parameter test therefore captures the disappearance of an implicit solve when the interaction is removed.

## 2. Polymer elasticity, spin and water waves

[Mező and Keady, §§2.2.5–6](https://arxiv.org/pdf/1505.01555#page=5) already identify the generalized Lambert forms of the water-wave and inverse Langevin problems. The question here is whether one inverse can replace the other under arbitrary finite nesting.

The inverse Langevin function used in polymer elasticity and classical paramagnetism solves $t=\coth x-1/x$, $0<t<1$, $x>0$. Put $Y=2x$. The zero introduced by clearing denominators is excluded. Then
$$
 e^Y=L_t(Y)=\frac{(1+t)Y+2}{(t-1)Y+2}.
$$
The original function increases from 0 to 1 since $\sinh x>x$ for $x>0$. In contrast, for each finite positive integer or half-integer spin $j$ the Brillouin function
$$
 B_j(x)=\frac{2j+1}{2j}\coth\!\left(\frac{2j+1}{2j}x\right)
       -\frac{1}{2j}\coth\!\left(\frac{x}{2j}\right)
$$
is rational in $v=e^{x/j}$, so its local inverse takes algebraic operations and a log. Its limit as $j\to\infty$ is $\coth x-1/x$. The inverse in this limit needs a solve by the theorem. Limits are outside our operations. See [Barsan's review, especially p. 11](https://rrp.nipne.ro/2020/AN72109.pdf#page=11).

For [linear capillary–gravity waves at finite depth](https://www.damtp.cam.ac.uk/user/hinch/teaching/D24c.pdf#page=1) write
$$
 \omega^2=(gk+\sigma k^3/\rho)\tanh(kh),\qquad
 Y=2kh,\quad u=2\omega^2h/g,\quad c=\sigma/(4\rho g h^2).
$$
With positive frequency, depth, density and gravity, $u>0$ and $c\ge0$. Set $P_c(Y)=Y+cY^3$. Then
$$
 u=P_c(Y)\tanh(Y/2),\qquad e^Y=W_{u,c}(Y)=\frac{P_c(Y)+u}{P_c(Y)-u}.
$$
Here $W_{u,c}$ denotes a rational function, distinct from Lambert $W$. There is one simple positive solution by strict increase from zero to infinity.

**Surface tension changes the minimum root count.** When $c=0$ the two ends each have one root. When $c>0$ the two cubics each have three distinct roots, with no common root. Critical points of $P_c$ are purely imaginary and have purely imaginary critical values, excluding $\pm u$. The [root-count theorem](SOLVES.md) and the [several-variable argument](ARITY.md) give an exact increase from one to three for variable $u$, even at fixed $c$. Repeated pure-gravity and inverse Langevin calls therefore cannot produce the capillary branch in this model.

### Neither of the two simplest inverses replaces the other

Give the formula field arbitrary exp, log and algebraic operations. Also allow arbitrary solves for which **one** of the two nonzero end polynomials is constant in the unknown, including ordinary Lambert $W$ and Kepler. Even with those operations and any finite number of calls to either inverse below, one cannot compute the other as a variable function.

* The targets $L_t$ and $W_{u,0}$ each have one simple finite zero and one simple finite pole. At the first dependence in [the rank proof](ARITY.md), a solve with a constant end cannot suffice. Indeed $w=qY+b$, $q=k/N$, $N>0$, and $(e^w)^N=e^{Nb}R(Y)^k$ for the target kernel $R$. At its zero and pole one obtains a root of each end of the step equation, in opposite order when $q<0$, by [the lifting argument](SOLVES.md).
* For a call to the other inverse with kernel $S$, we have an identity of rational functions
  $$
               S(qZ+b)^N=e^{Nb}R(Z)^k.
  $$
  This follows because $Y$ is transcendental over the prior field. Degenerate $S$ lacking either a finite zero or a finite pole cannot work. Comparing orders forces $q=\pm1$, and the original exponential gives $S(qZ+b)=e^b R(Z)^q$. The midpoint $M$ of the zero and pole satisfies $M_S=qM_R+b$. The directed difference $D=$ pole minus zero satisfies $D_S=D_R$, since a negative sign also interchanges the zero and pole.
* For Langevin, $M=2t/(1-t^2)$ and $D=4/(1-t^2)$. For pure gravity, $M=0$ and $D=2u$. When Langevin is the target, $b=-qM_R$ is nonconstant algebraic in $t$. When gravity is the target, the Langevin input $v$ of the call satisfies $4/(1-v^2)=2u$, so $b=2v/(1-v^2)$ is nonconstant algebraic in $u$ as well. Evaluating the identity at infinity makes $e^b$ algebraic over the same parameter field in either direction. This contradicts (1) of the rank proof for the nonconstant argument $b$.

Both inverses have minimum coefficient rank one, exponential degree one and end count one. Matching all three numbers still leaves this obstruction. The two-parameter $r$-Lambert inverse can supply either one by translating the pole to zero.

## 3. Five fixed numbers

The following examples give another consequence of the original number search. Each row uses a positive argument $Y$ satisfying $e^Y=R(Y)$ with algebraic coefficients.

| Example and inputs | Positive argument $Y$ | $R(Y)$ | Certified observable, truncated |
|---|---|---|---|
| Magnet, $J=1/2,\ h=1/4$ | $m+1/2$ | $(1+2Y)/(3-2Y)$ | $m=0.436977407258\ldots$ |
| Logistic, $b=a_1=0,\ \lambda=1$ | $-x$ | $(1-Y)/Y$ | $-x=0.401058137541\ldots$ |
| Langevin, $t=1/2$ | $2x$ | $(4+3Y)/(4-Y)$ | $x=1.796755984723\ldots$ |
| Gravity, $u=2,\ c=0$ | $2kh$ | $(Y+2)/(Y-2)$ | $kh=1.199678640257\ldots$ |
| Capillary–gravity, $u=2,\ c=1$ | $2kh$ | $(Y+Y^3+2)/(Y+Y^3-2)$ | $2kh=1.300187210893\ldots$ |

**Individual transcendence** follows immediately from [Hermite–Lindemann](https://encyclopediaofmath.org/wiki/Lindemann_theorem). A nonzero algebraic $Y$ would have transcendental exponential and algebraic right side. Each reported observable is an invertible rational affine transform of its argument.

**Joint algebraic independence, assuming [complex Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L149-L155).** At a first rational dependence, the [simple zero and pole argument](TRANSFERS.md) reduces it to $Y_i=\pm Y_j$. There is no additive constant in the number setting. Positivity excludes the minus sign, and the five rational functions are distinct, so a common transcendental argument cannot satisfy two of them. Hence the arguments are rationally independent. Schanuel gives transcendence degree at least five and the exponentials are rational in their arguments. The same conclusion holds for the five listed observables.

In fact they stay algebraically independent over the field generated from $\overline{\mathbb Q}$ by finite algebraic, exp, log and constant-end solves as above. In the [counting induction](SOLVES.md) neither end can be constant for a step that takes up any of these targets. Therefore all five remain algebraically independent after every allowed finite construction. Any hypothetical polynomial relation uses finitely many coefficients. This stronger conclusion also uses numerical Schanuel.

The same proof works for arbitrarily many distinct positive algebraic wave parameters $(u,c)$ with $c\ge0$ and algebraic Langevin inputs $0<t<1$. Two wave kernels coincide only when their $P_c/u$ agree, which recovers both parameters. The Langevin kernels are distinguished by their poles and take value $1$ at zero, whereas wave kernels take value $-1$ there.

## What was checked

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
