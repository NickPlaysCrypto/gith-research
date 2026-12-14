# A common spectral measure for every cut

12 December 2026 · Local proof draft. The argument below has numerical checks, no independent review or Lean certification. No historical priority claim.

## Statement

Multiply the three honeycomb edge weights by an activity $z$. Give $B_{ij}$ weights $u,v,t>0$ to $A_{ij},A_{i+1,j},A_{i,j+1}$ respectively, before multiplication by $z$. Monomers have weight one. Write $h(z)$ for log matching count per vertex in the bulk. Put $F(z)=\exp(2h(z))$ and $q=1/F$. The original target has $z=u=v=t=1$.

For any cut order defined below, the two forward free probabilities $x_s(z),y_s(z)$ are Stieltjes transforms with kernel $(1+z\lambda)^{-1}$. Their probability measures $\mu_{x,s},\mu_{y,s}$ are absolutely continuous away from zero. More precisely, a single bounded-density positive measure dominates $v\lambda\mu_{x,s}$ and $t\lambda\mu_{y,s}$ for **every order and either tie rule**. The measure for $q(z)$ has density at most $1/(\pi\sqrt{uv})$ everywhere up to null sets.

Consequently any nonzero jump $J_s(z)=x_{s^-}(z)-x_{s^+}(z)$ is nonrational as a function of $z$. This does not exclude algebraic functions, periods, formulas special to $z=1$ or finite matrix models in some other variable.

## 1. The local spectral representation

Keep all A sites. Keep B sites whose cell is strictly later than the origin in a translation-invariant total order making the two unit vectors positive. For a slope $s>0$ use the sign of $si+j$, with either orientation of $i$ for ties. At $0+$ use lexicographic order on $(j,i)$. Let $x_s,y_s$ be the free probabilities at $A_{10},A_{01}$. The finite-volume ratio for a site $p$ obeys
$$
M_G(p)=\frac{Z(G-p)}{Z(G)}=\left(1+z\sum_{j\sim p}w_{pj}M_{G-p}(j)\right)^{-1}.
$$

Form the rooted tree of finite simple paths starting at $p$, adding one new vertex per edge. Give the tree edge corresponding to an original edge of weight $w$ adjacency entry $\sqrt w$. Write $T$ for the tree adjacency. Schur complementation on the children of the root in $(I-i\sqrt z\,T)^{-1}$ gives exactly the recursion above. The diagonal equals that of $(I+zT^2)^{-1}$ by bipartite symmetry. Thus $M_G(p)=\int(1+z\lambda)^{-1}d\mu_p(\lambda)$, where $\mu_p$ is the spectral probability of $T^2$ at the root. Compare [Sinclair et al., Theorem 2.1](https://arxiv.org/pdf/1410.2595#page=10) and [Abért–Csikvári–Hubai](https://arxiv.org/abs/1405.6740).

All these measures lie in $[0,B]$ with $B=8\max(u,v,t)$. Indeed orient edges away from the root and use $2|ab|\le |a|^2/\sqrt2+\sqrt2|b|^2$ for parent and child. The root has at most three children, other nodes at most two, giving $\|T\|\le2\sqrt{2\max w}$. Each fixed moment is local. Finite exhaustions therefore converge by polynomial approximation on a common compact interval. This also gives uniform local approximation at any fixed positive $z$ without a contraction assumption for large activities.

The full lattice is vertex transitive even for these weights by translations and inversion interchanging A and B. Write $\rho$ for its root law of $T^2$. In finite boxes the derivative $2z h'(z)$ is the expected fraction of covered sites. The boundary has vanishing relative size at any fixed depth. Passing to the limit and integrating gives
$$
2h(z)=\int \log(1+z\lambda)\,d\rho(\lambda).
$$
The derivative divided by $z$ is bounded at zero by the common spectral bound. This argument also proves existence of the limiting pressure. Adding isolated A sites near edges of the box has no effect on the count and changes the vertex normalization by a vanishing fraction.

## 2. A geometric mean is also a boundary probability

In reverse order add one B at a time in a large box. Its own A site was isolated. Its two other neighbors have the two forward probabilities in the bulk. The same polynomial approximation controls every insertion away from the box boundary. Averaging the logarithms proves the ordered ratio identity, in the spirit of [Gamarnik–Katz](https://arxiv.org/abs/0807.1551),
$$
F(z)=1+z\big(u+v x_s(z)+t y_s(z)\big).
$$
Thus $q$ is the free probability at $B_{00}$ just after insertion. Denote its spectral measure by $\sigma$. In particular
$$
\int \frac{d\sigma(\lambda)}{1+z\lambda}
=\exp\left[-\int\log(1+z\lambda)\,d\rho(\lambda)\right].
$$
This identifies $\sigma$ with the law of the mean of a Dirichlet random probability measure with base $\rho$ and total concentration one by the [Cifarelli–Regazzini / Markov–Krein identity, equation (2)](https://arxiv.org/pdf/math/0505606#page=2). The graph proof does not require randomizing the weights.

At $0+$ the least positive cell is $(1,0)$. Hence translating the graph after insertion by this vector gives the graph before insertion. The origin A site after insertion is a leaf. The only incident edge is occupied with probability $uzq$. Therefore $x_0=1-uzq$. This specific self-similarity is the additional lattice input.

## 3. A scalar resolvent inside a hyperbolic disk

Use a complex spectral variable $w$ in the upper half-plane. For a measure $\eta$ write $G_\eta(w)=\int(w-\lambda)^{-1}d\eta(\lambda)$. Define
$$
G=G_\sigma=\exp\left[-\int \log(w-\lambda)\,d\rho(\lambda)\right],
\quad \tau(d\lambda)=t\lambda\,\mu_{y,0}(d\lambda),
\quad H=G_\tau .
$$
Use the logarithm with argument in $(0,\pi)$ in the upper half-plane. The exponential identity follows first for real $w>B$ by power series, then by analytic continuation. It is also $q(-1/w)=wG(w)$. The measure $\tau$ has mass $t(u+v)$ since the forward port $A_{01}$ has the two edges of weights $u,v$ in the $0+$ cut.

At $z=-1/w$, $x_0=1+uG$, $t y_0=t+H$. Substituting in the ordered ratio gives
$$
\boxed{\quad G(w)^{-1}+uv G(w)=w-(u+v+t)-H(w).\quad}                 \tag{1}
$$
This is a quadratic with an unknown analytic term. Its right side has strictly positive imaginary part while $\Im G<0$. Consequently
$$
0< \Im G\left(uv-|G|^{-2}\right),\qquad |G(w)|<1/\sqrt{uv}.
$$
There is also a lower bound $|G(w)|\ge1/(|w|+B)$ from its logarithmic formula. In particular $\int\log|w-\lambda|\,d\rho\ge\frac12\log(uv)$, including at real $w$ by taking the decreasing limit from above. Permuting the three lattice directions lets us choose the largest pair product. This resembles a [Thouless formula](https://arxiv.org/abs/1108.5370), but no identification with the density of states of an ergodic Jacobi matrix is required.

The function $\sqrt{uv}G$ takes values in the open lower half-disk. It is one-to-one on the upper half-plane. Indeed $L=\int\log(w-\lambda)d\rho$ has $\Im L'<0$, so the average derivative along any segment is nonzero. The exponential is injective on $0<\Im L<\pi$. At the original point,
$$
G(-1)=-e^{-2h(1)},\qquad 2\cosh(2h(1))=3+y_0(1)
$$
for unit weights. The second equality is a reduction to one boundary variable. It does not determine that variable.

## 4. A common bound on all boundary laws

The Poisson integral $-\Im G$ is bounded by $1/\sqrt{uv}$. A positive measure with a uniformly bounded Poisson integral is absolutely continuous with density bounded by that constant divided by $\pi$. For example, integrate against a nonnegative continuous compactly supported test function, then take the approximate-identity limit. Hence $\sigma$ has the claimed density bound.

Equation (1) and the lower bound on $|G|$ also bound $H$ for $-1\le\Re w\le B+1$, $0<\Im w\le1$. This open real neighborhood contains the support of $\tau$. The same Poisson argument proves that $\tau$ has bounded density. **Both measures have positive mass** for $u,v,t>0$, hence neither is a finite or countable sum of atoms.

For any slope and tie choice, apply $x_s(-1/w)=1+G_{\lambda\mu_{x,s}}(w)$ and the corresponding equation for $y_s$. Uniqueness of the Cauchy transform gives the identity of measures
$$
\boxed{v\lambda\mu_{x,s}+t\lambda\mu_{y,s}=uv\,\sigma+\tau=:\omega.}   \tag{2}
$$
Thus the weighted forward laws are complementary positive parts of one common measure. In particular $\omega$ is invariant under permutations of the three edge weights, and $\tau$ changes by the opposite multiple of $\sigma$ when $uv$ changes. An atom of an unweighted forward law at zero is still possible. This is a statement about **boundary measures**, not a claim of absolute continuity for the bulk matching measure $\rho$.

The Cauchy transform of any finite signed combination of the forward measures, if rational, has a measure supported at finitely many points by Stieltjes inversion on pole-free intervals. By (2) only the point zero can survive. Therefore a constant-coefficient combination that is rational in activity must be constant. In particular, since every jump has mass zero and vanishes at $z=0$, a nonzero jump cannot be rational. The leading rational-Dyck coefficient is nonzero at every positive reduced direction at isotropic weights, so this proves the functional exclusion there. The same boundary result excludes rational $q(z)$ and $F(z)$. It gives no arithmetic exclusion for a single evaluation.

## 5. A more specific target

At almost every real $\lambda$, write $U=\int\log|\lambda-s|d\rho(s)$, $\theta=\pi\rho((\lambda,\infty))$. The exponential formula and the boundary limit of (1) give
$$
\frac{d\sigma}{d\lambda}=\frac{e^{-U}\sin\theta}{\pi},\qquad
\frac{d\tau}{d\lambda}=\frac{(e^U-uv e^{-U})\sin\theta}{\pi}.
$$
For justification, the potential bound in §3 excludes atoms of $\rho$ and makes $U$ finite. Take real and imaginary parts of the logarithm by decreasing convergence and bounded convergence, then use Poisson inversion. Equivalently $d\sigma/d\omega=e^{-2U}$ on the set where the density of $\omega$ is positive. At the horizontal cut the fraction of the common weighted measure assigned to the first port is $uv e^{-2U}$. This is a pointwise description of what angular redistribution would have to determine. An independent formula for $\tau$, for example by an actual factorization of the half-plane operator, would solve (1) with the branch $G\sim1/w$.

The extreme case $t=0$ is a check. Then $H=0$ and (1) is exactly solvable with a single square root. The obstruction at positive $t$ is a continuous spectral measure of mass $t(u+v)$, however small $t$ is. Analytic continuous measures sometimes have elementary transforms, so this does not rule out a closed form.

## Checks

Exact spectral script · Recorded output. In the unit model nine orders and tie choices were checked through degree 18 using the earlier direct recursion and separately computed bulk moments. At six permutations of $(1,2,3)$, unit weights, and $(3,2,0)$ the program recomputes the full-plane coefficients through 12 and forward probabilities through 11. It also tests the permuted measure identity. Positive finite Hankel tests are consistency checks only.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
