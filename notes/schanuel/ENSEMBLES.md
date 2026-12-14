# A probability that needs all its inputs

12 December 2026 · Research draft for independent review · [Lean coverage](LEAN.md) · Exact finite checks

**An explicit three-input example.** Write $y(t)$ for the unique probability in $(0,1)$ satisfying
$$
              \log\frac{y}{1-y}+y=t .
$$
Take independent geometric counts $J,K$ on $\{0,1,\ldots\}$, with probabilities $(1-p)p^j$ and $(1-q)q^k$, where $0<p,q<1$. Consider the expected response
$$
              H(t,p,q)=\mathbb E\,y(t+J+\sqrt2\,K).
$$

The argument below gives three conclusions.

* At every fixed $p,q$, this bounded real analytic curve satisfies **no nonzero algebraic ordinary differential equation of finite order** over $\mathbb C(t)$.
* As a function of three variables, **all distinct mixed partial derivatives, including the function itself, are algebraically independent** over $\mathbb C(t,p,q)$. In particular there is no algebraic partial differential equation.
* No finite composition of smooth functions of at most two arguments can represent it on any nonempty open set, even allowing free rational arithmetic. The obstruction also applies to finite **regular** implicit systems built out of those operations. It does not concern approximation, continuous nonsmooth representations or singular encodings.

Each individual response obeys a first-order rational differential equation. The model averages over environments with different offsets. No measured material is assumed to follow it. The geometric weights make truncation simple even though exact finite representation is obstructed.

**An application to random computation.** With steps $\log 2,\log 3$, [the same construction](#8-three-coins-and-two-stacks) gives a three-coin sampling problem solvable with two stacks. One stack fails even with a finite supply of arbitrary smooth two-input probability functions.

**Evidence boundary.** This is a proposed theorem with a written proof using the classical differential Ax theorem. Its finite algebraic counting step is [checked in Lean](../../formal/schanuel-spectra/ShiftWindows.lean#L86). The analytic and Jacobian arguments are not formalized. The [historical comparison](#precedents-and-scope) does not settle novelty.

## 1. From a single logistic optimizer to a family of averages

Fix $\lambda>0$. More generally let $y(t)$ solve
$$
       \log\frac{y}{1-y}+\lambda y=t,\qquad
       x(t)=t-\lambda y(t),\qquad y(t)=\frac{e^{x(t)}}{1+e^{x(t)}}.
$$
The left side increases strictly from $-\infty$ to $+\infty$. This is the [single-group logistic problem](SCIENCE.md), with $x(t)$ minimizing $\tfrac12(x-t)^2+\lambda\log(1+e^x)$. The response satisfies
$$
              y'=R(y),\qquad R(Y)=\frac{Y(1-Y)}{1+\lambda Y(1-Y)}.
$$

Choose positive step sizes $\alpha_1,\ldots,\alpha_d$ linearly independent over $\mathbb Q$. For $d\ge1$ form
$$
  F_d(t,\mathbf q)=\sum_{\mathbf j\in\mathbb N_0^d}
       \mathbf q^{\mathbf j} y(t+\boldsymbol\alpha\cdot\mathbf j),
  \qquad H_d=\prod_{i=1}^d(1-q_i)\,F_d,\qquad 0<q_i<1 .
$$
Use $F_0=y$. The three-input example takes $\lambda=1$, $d=2$ and steps $1,\sqrt2$. For any fixed $\mathbf q$, averaging the optimizers $x$ instead gives
$t+\sum_i\alpha_i q_i/(1-q_i)-\lambda H_d$, an invertible rational affine change over the base.

**Regularity.** The inverse function theorem gives real analyticity of $y$. It also extends boundedly to a strip about the real axis. Indeed at $t_0$ put $b=y(t_0)$. With $h=t-t_0$, the equation for $Y=y(t_0+h)$ becomes
$$
             Y(1-b)-(1-Y)b\,e^{h-\lambda(Y-b)}=0 .
$$
At $h=0,Y=b$ the derivative in $Y$ is $1+\lambda b(1-b)\ge1$, even at the two endpoints of the compact parameter interval $0\le b\le1$. The holomorphic implicit function theorem and a finite subcover give a common radius and bound. The branches patch by uniqueness along the real axis. Thus all sums converge locally normally for $|q_i|<1$ and allow termwise differentiation. Work in the field of fractions of complex-valued real analytic functions on the entire real $t$-axis. Differentiation has constant field $\mathbb C$ and real translations act by automorphisms preserving $\mathbb C(t)$ setwise. This avoids any choice of global continuation across complex singularities.

## 2. Independent translates and the exact finite order

**Translate lemma.** For any distinct real offsets $a_1,\ldots,a_n$, the values as functions $y(t+a_i)$ are algebraically independent over $B=\mathbb C(t)$.

To prove this, first show that the $x(t+a_i)$ are rationally linearly independent modulo constants. In a putative constant linear combination, sending $t$ to $-\infty$ forces the coefficients to sum to zero because $y$ tends to zero. Taking the limit of the remaining constant part then gives $\sum_i c_i y(t+a_i)=0$.

Near $-\infty$ write $y(t)=g(e^t)$, where $g=z(1-g)e^{-\lambda g}$ is analytic at $0$ and $g(0)=0$. The Taylor series has infinitely many nonzero terms. A polynomial agreeing locally with $g$ would agree along the whole positive real axis, contradicting boundedness and nonconstancy. Consequently $\sum_i c_i e^{k a_i}=0$ for unbounded positive integers $k$. Divide by the largest base to the power $k$ and pass to the limit, then repeat. All $c_i$ vanish.

[Ax's differential theorem, Theorem 8.9](https://remijaoui.github.io/assets/pdf/Ax-Schanuel.pdf#page=5), now gives transcendence degree at least $n+1$ over $\mathbb C$ for the $n$ pairs $(x(t+a_i),e^{x(t+a_i)})$. Both coordinates are rational in $t,y(t+a_i)$. Adjoining $t$ costs at most one degree of transcendence. This proves the lemma. It uses no numerical Schanuel hypothesis.

**Finite order.** Write $f_0(Y)=Y$ and $f_{k+1}(Y)=R(Y)f_k'(Y)$. Then $y^{(k)}=f_k(y)$. At either simple pole of $R$, the rational functions $f_k$ for $k\ge1$ have pole orders $2k-1$, by induction. Consequently the functions
$$
                 f'_0=1,\quad f'_1,\ldots,f'_{n-1}
$$
are linearly independent, with pole orders $0,2,\ldots,2n-2$. For any nonzero complex constants $c_i$ the sum $S=\sum_i c_i y(t+a_i)$ has **minimum algebraic ODE order exactly $n$**. The Jacobian of $S,\ldots,S^{(n-1)}$ with respect to the $n$ independent translates has entries $c_i f'_k(Y_i)$. Its determinant is nonzero as a rational function. Indeed the evaluation vectors of linearly independent rational functions span the whole space, so one can choose $n$ evaluation points forming a basis. The characteristic-zero Jacobian criterion gives independence. Equivalently, differentiate a putative relation of minimum degree and use the invertible Jacobian to force every partial derivative of that relation to vanish. But $S,\ldots,S^{(n)}$ belong to a field of transcendence degree $n$, so they are dependent.

This is also an exact bound of $n$ state coordinates for a rational first-order system with rational readout and independent variable $t$. All derivatives of the readout of an $m$-state system belong to the field generated by $t$ and its $m$ states, so $m\ge n$. The separate translated responses attain $n$. Here $t$ is an input parameter and order measures exact differential description.

## 3. The short proof for a single geometric average

For fixed $0<q<1$, write $F(t)=F_1(t,q)$. For any $n\ge1$,
$$
             F(t)-q^n F(t+n\alpha_1)=
             \sum_{j=0}^{n-1}q^j y(t+j\alpha_1).
$$
If $F$ satisfied an algebraic ODE of order $m$, all its derivatives would generate a field of transcendence degree at most $m$ over $B$. Indeed take the first algebraically dependent derivative, use its separable minimal polynomial over the earlier derivatives and differentiate to express higher derivatives in the same field. The same holds for every translate. The left side therefore has differential field of transcendence degree at most $2m$. The right side has degree $n$ by Section 2. Take $n=2m+1$.

Thus one geometric average already escapes every finite-dimensional rational differential system with rational readout. This also rules out every finite formula built from algebraic operations, exp, log and the [scalar implicit exponential calls](DERIVATIONS.md#1-finding-the-necessary-call) of the earlier project on regular analytic charts. Each new exponential pair adds at most one degree of transcendence, and the derivative of each coordinate stays in the resulting field by the differentiation argument there. A finite formula would therefore have a finite bound on the transcendence degree of its derivatives.

The next step rules out identities involving several different averages, all their derivatives and all the geometric parameters.

## 4. Independent finite windows

Here is a useful general argument. Let $Z(t)$ be a vector of $m\ge1$ analytic functions and let
$$
                 Y_i=Z(t+ih)-A_i Z(t+(i+1)h),\qquad 0\le i<m,
$$
where $h$ is real and $A_i$ are $m$-by-$m$ matrices over $B$. If all $m^2$ entries of the $Y_i$ together are algebraically independent over $B$, then the entries of $Z$ are algebraically independent over $B$.

Otherwise each of the $m+1$ translated blocks has transcendence degree at most $m-1$ by translation. Their joint field can contain at most $(m+1)(m-1)=m^2-1$ algebraically independent elements, a contradiction. [ShiftWindows.shift_transfer](../../formal/schanuel-spectra/ShiftWindows.lean#L86) proves this step over abstract fields. Its translation hypothesis is that independence of a translated block implies independence of the initial one.

The matrix needed for geometric averaging is explicit. Let $T_q=q\partial_q$. For a sequence of functions $b_j(t)=b(t+j\alpha)$ put $Z_\ell(t)=\sum_{j\ge0} j^\ell q^j b_j(t)$, with $0^0=1$. Then
$$
 Z_\ell(t)-q^L\sum_{r=0}^{\ell}\binom{\ell}{r}L^{\ell-r}Z_r(t+L\alpha)
    =\sum_{j=0}^{L-1}j^\ell q^j b_j(t). \tag{1}
$$
This follows by reindexing the tail. These are the Euler derivatives of the series with respect to $q$. Equation (1) holds as well for every translate and every derivative in other variables.

**Weight matrix.** For distinct nonzero $q_1,\ldots,q_s$, the rows $(q,\ell)$ with $q$ in this list and $0\le\ell\le b$ give a square invertible matrix
$$
                    \left[j^\ell q^j\right]_{(q,\ell),j}
$$
on any $r=s(b+1)$ consecutive nonnegative indices. A column dependence would give a polynomial $P(z)=z^J Q(z)$ with $\deg Q<r$, annihilated at every $q$ by the first $b+1$ Euler operators starting at order zero. At nonzero points Euler and ordinary derivatives are related by an invertible triangular matrix. So each $q$ is a zero of $Q$ of multiplicity at least $b+1$, impossible unless $Q=0$.

## 5. All mixed derivatives in arbitrarily many variables

**Claim.** Write $\Gamma_d=\sum_i\mathbb Z\alpha_i$. Take finitely many real offsets $a$ distinct modulo $\Gamma_d$, and finitely many parameter vectors in $(0,1)^d$. For each distinct choice of offset, vector and nonnegative integer derivative orders, form
$$
          \partial_t^k T_{q_1}^{\ell_1}\cdots T_{q_d}^{\ell_d}
                       F_d(t+a,\mathbf q)
$$
by differentiating before evaluating the parameters. Every finite list of distinct such entries is algebraically independent over $\mathbb C(t)$.

Enlarge the list to a box with all offsets, all combinations of the sampled values in each parameter coordinate and all derivative orders from zero up to their respective maxima. It suffices to prove independence for that box.

### One geometric coordinate

For one offset, let $k=0,\ldots,K$, use $r$ weight rows as in Section 4 and take $L=r(K+1)$ in (1). The right sides are $L$ functions of the $L$ independent translates of $y$. The Jacobian has entries
$$
                   j^\ell q^j f'_k(Y_j),\qquad 0\le j<L.
$$
Its determinant is nonzero. To see this, specialize the **formal** $Y_j$ to one common value $z_g$ in each of $K+1$ successive groups of $r$ columns. The $z_g$ can be chosen so the $K+1$ vectors $(f'_k(z_g))_{k=0}^K$ form a basis by Section 2. In group $g$, the weight columns form a basis by Section 4. The full columns are tensor products of those weight columns with the vector for $z_g$. Together they form a basis. The specialization only witnesses a rational determinant. It does not assert that actual translates coincide.

Let $m$ be the total number of entries across all offsets in the enlarged box. Take $m$ consecutive windows of length $L$, starting at $t+iL\alpha_1$ for $0\le i<m$. All translates used are distinct, including across offsets, by the coset hypothesis. The Jacobian over all windows is block diagonal in disjoint sets of independent translates. Thus all $m^2$ entries on the right of (1) are jointly independent. Apply Section 4 with $h=L\alpha_1$.

### Induction on the number of geometric coordinates

For the last parameter use its $r$ weight rows and now take $L=r$. For every fixed combination of all earlier derivatives, earlier parameter samples, time order and offset, (1) is an invertible linear transformation of $r$ translates of the respective derivative of $F_{d-1}$. Use $m$ consecutive windows as above with $h=r\alpha_d$.

All offsets $a+j\alpha_d$ arising across these windows are distinct modulo $\Gamma_{d-1}$ for distinct pairs $(a,j)$. Indeed a coincidence would force the two original offsets to agree modulo $\Gamma_d$, hence to be equal, and then rational independence of the step sizes forces equality of the indices. The induction hypothesis supplies joint independence of the inputs to these invertible transformations, across all earlier parameters and derivative orders. Thus the $m^2$ window entries are independent, and Section 4 completes the induction.

**Removing the specializations.** Multiplication by the normalizing factor $\prod_i(1-q_i)$ and passage between Euler and ordinary derivatives are invertible triangular transformations on each finite box at all interior sample points. The claim therefore holds for $H_d$ with ordinary mixed derivatives. A polynomial relation over $\mathbb C(t,\mathbf q)$ would, after clearing denominators, specialize to a nonzero polynomial relation over $\mathbb C(t)$ for some interior choice of the parameters. This is impossible. An identity on any nonempty open set would extend to the connected domain by real analyticity.

In particular, even fixing all the weights leaves no algebraic ODE. For a collection of distinct parameter vectors the corresponding time signals at a common offset are differentially algebraically independent. The coset restriction matters for different offsets because (1) itself links shifts.

## 6. A strict hierarchy for smooth computation

A smooth gate of arity $d$ is any fixed $C^\infty$ scalar function with at most $d$ real arguments. Its inputs may themselves be previous outputs. Permit free rational arithmetic wherever defined. A finite circuit of $G$ gate occurrences can supply at most
$$
                         G\binom{N+d}{d}
$$
scalar gate values and partial derivatives through order $N$. Treat those as formal symbols at each point. By the chain rule all output partial derivatives through order $N$ are rational expressions in those symbols and the inputs. An output depending on $d+1$ inputs has $\binom{N+d+1}{d+1}$ entries through that order, counting the function.

For $N$ sufficiently large there are more entries than symbols. Algebraic dependence in the rational function field of the symbols gives a nonzero polynomial over the input field vanishing on all output derivatives of the circuit in this list. It holds upon substituting the actual symbols. This count does not require the ring of smooth functions to be a domain. It contradicts Section 5 for $H_d$. The conclusion holds for any finite depth, including repeated uses of a gate or reuse of an intermediate result.

**Implicit systems.** Suppose the circuit also involves $s$ unknown scalar functions determined by $s$ equations built from the same allowed gates and arithmetic, with invertible Jacobian in the unknowns on the chart. The $s$ unknown values add at most $s$ symbols. For $N\ge1$, implicit differentiation solves for derivatives of each positive order by inverting that same Jacobian, with right sides rational in lower derivatives and gate data up to that order. Thus $s+G\binom{N+d}{d}$ symbols suffice. The same contradiction holds. This covers regular algebraic branches of any arity via polynomial equations. Singular systems without a regular chart are outside this argument.

**What this means for three inputs.** No finite smooth binary circuit computes $H(t,p,q)$ on an open set. Even a finite recurrent network interpreted as a regular equilibrium of smooth binary gates and arithmetic cannot compute it exactly. This does not exclude an unrestricted three-input gate, an approximation on a compact set, a merely continuous representation or an infinite computation.

## 7. Finite truncations and a quantitative test

For a finite rectangular grid of counts, keep distinct steps as above. Let the grid contain $N+1$ disjoint translated copies of $\{0,\ldots,N\}^d$ with integer coordinates. Then even the **finite** sum has independent mixed derivatives
$$
       \partial_t^k \prod_{i=1}^d T_{q_i}^{\ell_i},\qquad
                       0\le k,\ell_i\le N,
$$
over $\mathbb C(t,\mathbf q)$, applied to the sum. In particular all derivatives of total order at most $N$ are independent.

At fixed interior weights each column in the Jacobian with respect to the independent translated probabilities has the nonzero scalar factor $\mathbf q^{\mathbf j}$. Remove these factors. The remaining entries are $\mathbf j^{\boldsymbol\ell} f'_k(Y_{\mathbf j})$. In each chosen box specialize the formal $Y$ variables to a common value $z_g$. Ordinary tensor-product polynomial interpolation on a grid of side $N+1$ gives full rank for the monomials in each box. Use the $N+1$ independent derivative vectors at $z_g$ as in Section 5. The resulting square minor is nonzero. Extra sites do not affect this minor. Specialization in $\mathbf q$ proves the result as a function of all variables. Dividing by the finite sum of weights, which is rational and positive, preserves the rank by triangularity.

An explicit circuit with arbitrary smooth gates of arity at most $d$ and free rational arithmetic therefore needs at least
$$
                 \left\lceil\frac{N+d+1}{d+1}\right\rceil
$$
gate occurrences. This is a lower bound and no claim of sharpness is made. For instance a $27\times27$ grid has nine disjoint $9\times9$ boxes. With $N=8$, the bound gives at least four binary gates. This finite version is weaker than the order bound of Section 2 for rational state systems but allows arbitrary smooth gate functions.

**Approximation remains easy to bound.** For independent counts and cutoff $0\le j_i<L_i$, the omitted probability is $1-\prod_i(1-q_i^{L_i})\le\sum_i q_i^{L_i}$. Since the response lies in $(0,1)$, this bounds both the error from dropping the tail and the error of conditioning on the retained box. In the three-input example, $p=q=1/2$ and $L_1=L_2=21$ give absolute error at most $2^{-20}<10^{-6}$. This bound assumes exact evaluation of each retained response.

## 8. Three coins and two stacks

Here the number of inputs becomes a resource bound for exact random sampling. Use the same $d=2,\lambda=1$ family with steps $\log 2,\log 3$, rationally independent by unique factorization. Let $x,p,q$ be three unknown coin biases in $(0,1)$. Define
$$
 t=\log\frac{x}{1-x}+\frac12,\qquad
 B(x,p,q)=\mathbb E\,y(t+J\log 2+K\log 3)
$$
with $J,K$ as at the start. The change from $t$ to $x$ is invertible by a smooth unary gate.

**Proposed separation.** A finite program with two unbounded stacks can sample one bit of bias $B$, using only independent flips of the three coins, with finite expected input flips at every interior point. No finite-control probabilistic machine with a single stack and finite stack alphabet can do so on any nonempty open set, even if its finite transition table gets extra coins whose biases are given by arbitrary finite smooth binary circuits in the inputs. The stack machine can inspect the control and top symbol and replace that symbol by a fixed finite word per transition. No other work tape, mutable real registers, head that scans the stack or access to the entire stack is allowed. The extra biases are a fixed finite menu, independent of the stack height.

### Upper bound by an exact sampler

First count successes before the first failure of the $p$ and $q$ coins to obtain $J=j,K=k$. Keep these two counts fixed throughout the remaining recursion. Get independent fair bits by tossing the $x$ coin in pairs until the two outcomes differ and using the first bit. Each fair bit costs $1/[x(1-x)]$ flips in expectation. Fair bits give an event of probability $1/i$ by generating a uniform integer below $i$ by binary rejection.

1. **Propose a bit.** If the $x$ coin succeeds, propose 1. Otherwise propose 0 with probability $2^{-j}3^{-k}$ by independent fair and one-in-three tests. In the remaining case repeat this step. Thus the proposal probability $r$ satisfies $r/(1-r)=[x/(1-x)]2^j3^k$.
2. **Draw an independent count.** Generate $n$ successes before the first failure of a fair coin. Accept $n$ with probability $1/n!$ by the tests $1/i$ for $2\le i\le n$, retrying this step alone on rejection. The normalized law is $\operatorname{Poisson}(1/2)$ since the accepted masses are $2^{-n-1}/n!$.
3. **Check for a match.** Make $n$ independent recursive calls starting at step 1 with the same $j,k$. If any child equals the proposed bit, discard this proposal and restart at step 1. Otherwise return the proposed bit. One can stop at the first match.

**Termination comes first.** Dominate the tree of attempts by drawing all $n$ children and, whenever $n>0$, an additional child for a potential restart. Independent counts at distinct nodes give an offspring mean
$$
                 \mu=\tfrac12+1-e^{-1/2}<1 .
$$
The expected number of potential attempts is $\sum_{h\ge0}\mu^h=1/(1-\mu)<9.4$, so termination is almost sure. Conditional on $j,k$, the expected proposal cost is at most $C_x(1+j+k)$ for a finite constant $C_x$ because the probability of accepting each proposal trial is at least $x$. Drawing a Poisson count has finite expected fair-bit cost by the geometric tail of its candidate and the positive probability of acceptance. Summing over the potential tree is valid since a node's presence depends only on its ancestors. Geometric $J,K$ have finite means. This proves the claimed input-flip bound, also uniformly on compact interior boxes. It gives no constant bound on memory or worst-case work.

**Correct bias.** Let $u$ be the conditional success probability of the terminating procedure for fixed $j,k$. The probabilities of returning 1 and 0 on one attempt, before a possible restart, are $r e^{-u/2}$ and $(1-r)e^{-(1-u)/2}$ by Poisson thinning. Their ratio is the final odds. Hence
$$
        \log\frac{u}{1-u}+u=\log\frac{r}{1-r}+\frac12
                           =t+j\log 2+k\log 3.
$$
The left side is strictly increasing. This gives exactly the required $y$ and averaging gives $B$. The integer operations and recursion can be performed on an ordinary tape, represented by two stacks holding the symbols to the left and right of the head with the current symbol in the control. The algorithm never reads the numerical biases. Executable sampler uses explicit frames and integer operations. Only its separate comparison routine uses floating point.

### Lower bound even with smooth auxiliary coins

Treat the finitely many transition probabilities as parameters $\theta$ in a product of simplices. A pushdown machine's probability of returning 1 has a semialgebraic graph as a function of $\theta$, including at singular parameter choices. Here are the details.

Arrange that halting empties the stack in an output state, by deterministic draining, and start with a single symbol by adding an initial rule. For each control $a$, top symbol $X$ and control $b$, let $P_{aXb}$ be the probability of consuming $X$ and everything pushed in its place, returning in control $b$ on first exposing the untouched suffix. A pop contributes the transition probability times an indicator of the final control. A replacement by one symbol contributes the transition probability times its corresponding return probability. For a replacement by two symbols the contribution is the transition probability times a sum over intermediate controls of products of two return probabilities. Longer fixed words give finite sums of products in the same way. This is a finite polynomial system with nonnegative coefficients at valid $\theta$.

Iteration from zero sums finite return trees of bounded height. Their increasing union counts every finite return, and the limit by continuity is the least nonnegative fixed point. This is the standard [pushdown return calculation, Theorem 3.5](https://www.pure.ed.ac.uk/ws/files/17904331/Esparza_Kucera_ET_AL_2006_Model_Checking_Probabilistic_Pushdown_Automata.pdf#page=11). The condition of being the least nonnegative fixed point is first-order over the reals. The output probability is a sum of designated coordinates. [Real quantifier elimination](https://ora.ox.ac.uk/objects/uuid%3A653a4f42-8eb0-4cf3-8c29-76b2ec76d2d8/files/dsb397912h#page=17) gives a finite Boolean combination of polynomial sign tests defining its graph.

Suppose now that $\theta$ is supplied by smooth binary circuits and the output equals $B$ on an open set. At any graph point $(\theta,v)$ some test polynomial must vanish there without vanishing identically as a polynomial in the last variable at that $\theta$. Otherwise the same sign pattern would persist on an interval of $v$, contradicting uniqueness. At a root of multiplicity $h$, the $(h-1)$st derivative in the last variable then vanishes with nonzero first derivative. There are only finitely many test polynomials and derivative orders. On some nonempty open subset the same choice works throughout. Indeed shrink the open set successively for each of the finitely many continuous tests and their derivatives evaluated at $(\theta,B)$, keeping an open subset where it is nonzero if possible and otherwise keeping the identically zero test.

This gives a regular scalar polynomial equation for $B$ over those smooth circuit outputs on that subset. Substitute $x=1/(1+e^{1/2-t})$. The result contradicts Section 6. This argument handles a singular original fixed point without assuming that the transition probabilities are algebraically independent or that the full return system has a nonsingular Jacobian.

**Any number of input coins.** For each $d\ge1$, take the first $d$ primes $b_i$ and steps $\log b_i$. Unique factorization gives the required rational independence. With $d+1$ raw biases $x,q_1,\ldots,q_d$ draw the $d$ geometric counts and replace the probability of accepting a proposed zero by $\prod_i b_i^{-j_i}$ using one-in-$b_i$ tests. The same proof gives a two-stack sampler with finite expected input flips. Section 6 and the graph argument exclude every one-stack machine with a finite menu of transition biases computed by smooth gates of arity at most $d$. Thus the example persists as the permitted number of inputs to each auxiliary gate grows.

**Scope.** The unusual feature is resistance to arbitrary smooth two-input auxiliary biases. A separation with only raw coins follows for many other examples from classical algebraicity restrictions. The algorithm samples a bit exactly. It need not print the real probability, and the lower bound concerns the specified stack model.

## Precedents and scope

* [Ostrowski, 1920, Theorems 2–4, English translation](https://arxiv.org/pdf/2211.02088#page=11) already uses the absence of algebraic PDEs and [counts derivatives to exclude superpositions](https://arxiv.org/pdf/2211.02088#page=16), including for the polylogarithm. The general obstruction and the observation that smooth superposition differs from continuous superposition have a long history. [Farhoodi, Filom, Jones and Kording](https://arxiv.org/pdf/1904.02309#page=4) discuss the connection with networks and Hilbert's thirteenth problem. No solution of the general algebraic Hilbert problem is claimed.
* [Adamczewski, Dreyfus and Hardouin](https://arxiv.org/abs/1910.01874) and [Dreyfus](https://arxiv.org/abs/2212.00388) study hypertranscendence in linear difference equations. The forcing in (1) here is a nonlinear implicit response or its lower-dimensional average, with algebraically independent translates. The finite window argument uses this independence directly.
* [Mossel and Peres](https://arxiv.org/abs/math/0304143) give classical restrictions for finite and pushdown coin machines. [Paes Leme and Schneider](https://arxiv.org/abs/2202.07216) study unrestricted multiparameter simulation. [Long's December 2026 Hexagon preprint](https://hexagonmath.org/2612.01352v1) claims a characterization in the single-input pushdown model. No result here depends on that claim. The comparison of interest is the finite menu of smooth lower-arity auxiliary biases in Section 8.
* The [logistic starting point](SCIENCE.md#1-a-weighted-intercept-and-a-magnet) and the [use of generalized Lambert functions in optimization](https://opt-ml.org/papers/2020/paper_88.pdf#page=35) are background. The proposed contribution to check against prior work is the explicit bounded family, joint independence after fixing multiple sets of weights, the dimension induction via disjoint translates, and the finite truncation bound.
* This extends the earlier [two-parameter argument](DERIVATIONS.md) in a different direction. The family of target functions is new to this project. The present proof uses differential Ax again but does not assume the earlier minimum-rank theorem. In particular it does not establish an obstruction to arbitrary unary smooth gates for the original two-parameter equation.

## Verification

[ShiftWindows.lean](../../formal/schanuel-spectra/ShiftWindows.lean) checks the finite algebraic transfer used in Section 4. It assumes the independence of the window entries and the shift implication. The proof that these hypotheses hold for the displayed functions, the analytic arguments, the derivative interpolation and the circuit counts are written proofs for review.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
