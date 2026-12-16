# Sharp contraction of Petz metrics under a uniform output eigenvalue bound

**Author:** nickplayscrypto · Independent researcher  
Preprint v1 · 16 December 2026 · 10.5281/zenodo.25301666

**Abstract.** Suppose a complex-linear trace-preserving map satisfies $\Phi(\rho)\ge\delta I_d$ in Löwner order on every density matrix, with $\delta>0$ and $d\ge2$. We prove the sharp squared-length bound $(1-d\delta)^2/(1-(d-2)\delta)$ for every probability mixture in (2), the normalized symmetric Petz family. This is the classical Potts relative-entropy coefficient of Gu and Polyanskiy. A binary channel with commuting outputs gives equality for all mixtures. The maximum over metrics equals the larger of the SLD and RLD coefficients. Even without a floor this reduction holds for maps preserving faithful states with finite endpoint coefficients. For the integral family under the floor, we formalize the bound, endpoint identity and simultaneous equality of coefficients in Lean 4.

## 1. The sharp constant

Write $\mathcal D_n$ for the positive semidefinite complex $n\times n$ matrices of trace one and $\mathcal D_n^+$ for the positive definite ones. A tangent $X$ is Hermitian and traceless. For a squared metric $g$ and a map taking faithful states to faithful states, set
$$
 \eta_g(\Phi)=\sup_{\rho\in\mathcal D_n^+,\,X\ne0}
 \frac{g_{\Phi(\rho)}(\Phi(X))}{g_\rho(X)} .
$$
The supremum is zero if no such tangent exists. We write $A\ge B$ when $A-B$ is positive semidefinite. Section 2 specifies the metrics and the symmetric and right logarithmic derivative endpoints, SLD and RLD.

**Theorem 1.** Let $\Phi:M_n(\mathbb C)\to M_d(\mathbb C)$ be complex linear and trace preserving, with $n,d\ge1$. Suppose $\Phi(\rho)-\delta I_d$ is positive semidefinite for every $\rho\in\mathcal D_n$, where $\delta>0$. Then $\delta\le1/d$, and over all probability mixtures of the kernels in (2),
$$
 \sup_g \eta_g(\Phi)=\max\{\eta_{\mathrm{SLD}}(\Phi),\eta_{\mathrm{RLD}}(\Phi)\}
 \ \le\ C_d(\delta):=\frac{(1-d\delta)^2}{1-(d-2)\delta}<1 .\quad\text{(1)}
$$
For each $d\ge2$ and $0<\delta\le1/d$ there exists a completely positive trace-preserving map with $n=2$, satisfying the same floor $\delta$ on all states, for which $\eta_g(\Phi)=C_d(\delta)$ for every $g$.

**Why the boundary matters.** The floor includes Hermiticity. Scaling gives positivity on the full positive cone, and taking traces gives $d\delta\le1$. If all outputs on the closed state space are faithful, compactness and continuity of the smallest eigenvalue supply such a floor. In particular $\Phi$ preserves Hermiticity by linearity. Preserving only the interior allows the identity map, with coefficient one when $n\ge2$. For $d=1$ the output tangent vanishes. The constant is optimal over maps at fixed $(d,\delta)$ for each $n,d\ge2$.

**A three-dimensional example.** At $d=3$ and $\delta=1/4$, at most $1/12$ of the squared length survives. A binary channel attains this bound. Proposition 6 gives a separate analytic example with three zero Choi eigenvalues.

## 2. Why two metrics suffice

In a density eigenbasis with eigenvalues $p_i>0$, define
$$
\begin{aligned}
 g_{s,\rho}(X)&=\sum_{i,j} w_s(p_i,p_j)|X_{ij}|^2,\qquad 0\le s\le 1,\\
 w_s(x,y)&=\frac{1+s}{2}\left(\frac1{x+sy}+\frac1{sx+y}\right).
 \qquad\text{(2)}
\end{aligned}
$$
We use $g_{\mu,\rho}(X)=\int g_{s,\rho}(X)\,\mathrm d\mu(s)$ for any Borel probability measure on $[0,1]$. Repeated eigenvalues cause no ambiguity since each pair of eigenspaces contributes a multiple of the squared Hilbert--Schmidt norm of a block. Petz [8] characterizes monotone metrics by operator means. For the integral representation see Lesniewski and Ruskai [9], equations (35)--(37) and Theorem 2.13. Hiai and Ruskai [4], Proposition 2.1(ii) and their equations (8)--(10), give the normalized symmetric form used in (2). This identification with the operator-convex parametrization is background.

At $s=1$ we obtain SLD with weight $1/A$, and at $s=0$ we obtain RLD with weight $1/H$, where
$$
 A(x,y)=\frac{x+y}{2},\qquad H(x,y)=\frac{2xy}{x+y}.
$$
A comparison of the weights alone cannot order the ratios, since the metric changes on both sides of a map. The useful identity is for the reciprocal weight. Put $\beta=((1-s)/(1+s))^2$ and $\alpha=1-\beta$. Direct multiplication gives
$$
 \frac1{w_s(x,y)}=\alpha A(x,y)+\beta H(x,y).                    \tag{3}
$$

**Lemma 2 (splitting a tangent).** For every fixed $\rho$ and $s$,
$$
 g_{s,\rho}(X)=
 \min_{X=\alpha U+\beta V}
 \big\{\alpha g_{1,\rho}(U)+\beta g_{0,\rho}(V)\big\},             \tag{4}
$$
where the minimum is over traceless Hermitian $U,V$.

*Proof.* Weighted Cauchy--Schwarz gives
$|\alpha u+\beta v|^2\le(\alpha A+\beta H)(\alpha|u|^2/A+\beta|v|^2/H)$.
Sum this bound entrywise over $i,j$. Equality holds for $U_{ij}=Aw_sX_{ij}$ and $V_{ij}=Hw_sX_{ij}$, with all weights evaluated at $(p_i,p_j)$. Symmetry preserves Hermiticity. On the diagonal both multipliers are one, so both traces vanish. This formula includes the endpoints without dividing by $\alpha$ or $\beta$. $\square$

**Endpoint reduction.** Suppose both endpoint inequalities hold at $\rho$ for every tangent with a common constant $K$. Apply the map to the minimizing split in (4). Its images give an admissible split at the output, so
$$
 g_{s,\Phi(\rho)}(\Phi X)\le
 K\big(\alpha g_{1,\rho}(U)+\beta g_{0,\rho}(V)\big)=K g_{s,\rho}(X).
$$
Integrate this inequality before taking any supremum. The reverse inequality for the supremum in (1) follows by choosing either endpoint atom. This argument also works for Hermiticity- and trace-preserving linear maps with faithful images of all faithful states and finite endpoint coefficients. That more general observation is analytic only. The formal equality in (1) assumes the stated positive floor. Sections 3 and 4 supply a finite common bound under that hypothesis.

## 3. The positive residual map

A uniform eigenvalue bound permits subtraction of a small multiple of the identity on every state. The remainder is positive, but it may fail complete positivity. We first prove exactly the monotonicity needed for this remainder.

**Lemma 3.** Let $\Psi$ be complex linear, positive and trace preserving. At any $\rho>0$ of trace one with $\sigma=\Psi(\rho)>0$, for every traceless Hermitian $X$ and every $s\in[0,1]$ we have
$g_{s,\sigma}(\Psi X)\le g_{s,\rho}(X)$.

*Proof.* We use Kadison's inequality [10], Theorem 1, $T(D)^2\le T(D^2)$ for a unital positive map $T$ and Hermitian $D$. Indeed write $D=\sum_i t_i P_i$ in spectral projections, set $E_i=T(P_i)$ and $B=T(D)$. Then
$$
 T(D^2)-B^2=\sum_i(t_i I-B)E_i(t_i I-B)\ge0,
$$
since $\sum E_i=I$ and $\sum t_i E_i=B$.

For SLD, completing the square gives
$$
 g_{1,\rho}(X)=\max_{D=D^*}\{2\operatorname{Tr}(XD)-\operatorname{Tr}(\rho D^2)\}.             \tag{5}
$$
The maximizer has entries $2X_{ij}/(p_i+p_j)$. The trace adjoint $\Psi^*$ is unital by trace preservation and positive by self-duality of the positive cone. For an output observable $D$, the variational expression at $\sigma$ is
$$
 2\operatorname{Tr}(X\Psi^*D)-\operatorname{Tr}(\rho\Psi^*(D^2))
 \le 2\operatorname{Tr}(X\Psi^*D)-\operatorname{Tr}(\rho(\Psi^*D)^2)\le g_{1,\rho}(X).
$$

For Hermitian $X$ the RLD formula is $g_{0,\rho}(X)=\operatorname{Tr}(X\rho^{-1}X)$. Apply Kadison's inequality to
$$
 T(D)=\sigma^{-1/2}\Psi(\rho^{1/2}D\rho^{1/2})\sigma^{-1/2},
 \qquad D=\rho^{-1/2}X\rho^{-1/2}.
$$
This $T$ is unital and positive. Taking the trace against $\sigma$ and using cyclicity and trace preservation gives
$$
 \operatorname{Tr}((\Psi X)\sigma^{-1}(\Psi X))\le\operatorname{Tr}\Psi(X\rho^{-1}X)
 =\operatorname{Tr}(X\rho^{-1}X).
$$
Lemma 2 concludes the proof. $\square$

**RLD precedent.** The RLD endpoint follows also from Hiai and Mosonyi [3], Remark 3.14. Their divergence for $f(u)=u^2$ is monotone under positive trace-preserving maps. For sufficiently small nonzero real $t$, $\rho+tX$ is a state and
$$
 \operatorname{Tr}[(\rho+tX)^2\rho^{-1}]=1+t^2\operatorname{Tr}(X\rho^{-1}X),
$$
by cyclicity and $\operatorname{Tr} X=0$. Use the same expansion at $(\sigma,\Psi X)$ and cancel the constant terms, then divide by $t^2$.

**Corollary (positive maps).** Under Lemma 3, integration gives monotonicity for every measure in (2), hence for every normalized symmetric Petz metric by the external representation theorem. For BKM this also follows by taking the second variation of relative-entropy monotonicity [5] with the expansion in Proposition 7.

**Factoring the channel.** Fix $0<b<\delta$ and write $a=1-db>0$. Define
$$
 \Psi(Z)=\frac{\Phi(Z)-b\operatorname{Tr}(Z)I_d}{a},\qquad
 D_b(W)=aW+b\operatorname{Tr}(W)I_d.                                        \tag{6}
$$
Both maps preserve trace and $\Phi=D_b\circ\Psi$. The residual $\Psi$ takes states to matrices bounded below by $(\delta-b)I_d/a$, so Lemma 3 applies. In particular no inverse at a singular residual state is needed. It remains to bound $D_b$ on faithful states of dimension $d$.

## 4. Where the factor of two enters

Let $\sigma$ have eigenvalues $p_i>0$ summing to one. Then $D_b(\sigma)$ has eigenvalues $q_i=ap_i+b$ in the same basis. A tangent $Y$ maps to $aY$. The trace constraint gives the denominator $a+2b$. We give a direct proof of the classical inequality below. Section 6 derives it also from [2].

**Lemma 4 (diagonal estimate).** Let $p_i>0$ with $\sum_i p_i=1$ and take arbitrary $a,b>0$. If $x_i\in\mathbb R$ and $\sum_i x_i=0$, then
$$
  (a+2b)\sum_i\frac{x_i^2}{ap_i+b}\le \sum_i\frac{x_i^2}{p_i}.   \tag{7}
$$
*Proof.* Subtract the left side from the right and divide by $b$. The result is
$$
 \sum_i \frac{1-2p_i}{ap_i+b}\frac{x_i^2}{p_i}.
$$
If no probability exceeds $1/2$, every term is nonnegative. Otherwise label the unique exceptional probability $p_1$. We can assume $d\ge2$ since a single coordinate has $x_1=0$. For $i>1$ we have $p_i\le1-p_1<p_1$, so the coefficient of $x_i^2/p_i$ is at least $(2p_1-1)/(ap_1+b)$. The negative term is covered because
$$
 \sum_{i>1}\frac{x_i^2}{p_i}\ge \frac{(\sum_{i>1}x_i)^2}{1-p_1}
 =\frac{x_1^2}{1-p_1}\ge \frac{x_1^2}{p_1}.
$$
This proves (7). $\square$

**Off-diagonal terms.** For SLD, $p_i+p_j\le1$ when $i\ne j$, and hence $q_i+q_j\ge(a+2b)(p_i+p_j)$. For RLD, use (7) on the vector $e_i-e_j$ to get
$$
 (a+2b)(q_i^{-1}+q_j^{-1})\le p_i^{-1}+p_j^{-1}.
$$
Together with (7) on the diagonal of $Y$, these give
$g_{s,D_b(\sigma)}(aY)\le a^2 g_{s,\sigma}(Y)/(a+2b)$ at both endpoints. Apply Lemmas 2 and 3 to (6) and let $b$ increase to $\delta$. The denominator tends to $1-d\delta+2\delta>0$. Writing $r=1-d\delta\in[0,1)$ gives $r^2<r+2\delta$. This proves the upper bound, including $\delta=1/d$.

**Sharpness.** Fix two orthogonal output basis vectors. Measure a binary input in its standard basis and, on outcome $i=1,2$, prepare $\tau_i=r|i\rangle\langle i|+\delta I_d$. The map $Z\mapsto\sum_i Z_{ii}\tau_i$ is trace preserving with the required floor. Each ampliation sends a positive block matrix to a sum of positive diagonal blocks tensored with $\tau_i$. At $\rho=I_2/2$ and $X=\operatorname{diag}(1,-1)$ all metrics have ratio
$$
 \frac{2r^2/(r/2+\delta)}{4}=\frac{r^2}{r+2\delta}.
$$
This classical witness works for every measure. For larger inputs partition the basis into two nonempty groups, measure the group, and distribute each input mass and tangent entry uniformly within its group. This preserves faithfulness and the diagonal ratio.

## 5. Two channels and equality cases

Propositions 5--7 are analytic deductions outside the Lean verification.

**Proposition 5 (depolarization).** For $d\ge2$, $0<\delta\le1/d$ and $r=1-d\delta$, let $D_\delta(Z)=rZ+\delta\operatorname{Tr}(Z)I_d$. For every mixture in (2) we have $\eta_g(D_\delta)=C_d(\delta)$. A faithful input and nonzero tangent attain this supremum if and only if $d=2$ or $r=0$.

*Proof.* Theorem 1 gives the upper bound. Take $\rho=\operatorname{diag}(p,p,\epsilon,\ldots,\epsilon)$ with $p=(1-(d-2)\epsilon)/2$ and $0<\epsilon<1/d$. For $X=\operatorname{diag}(1,-1,0,\ldots,0)$ all mixtures use the same diagonal weight $1/x$. The ratio $r^2 p/(rp+\delta)$ tends to $C_d(\delta)$ as $\epsilon\downarrow0$. For $d=2$ this is equality at $I_2/2$. For $r=0$ every ratio is zero.

Let $d\ge3$, $r>0$ and $\rho$ be faithful. Apply Section 4 with $a=r$ and $b=\delta$ directly to $D_\delta$. Inequality (7) is strict for a nonzero traceless diagonal. When $p_i\le1/2$ for all $i$, at most one equals $1/2$ and a nonzero traceless vector cannot be supported on it alone. When $p_1>1/2$, the last comparison in Lemma 4 is strict if $x_1\ne0$, and otherwise only positive coefficients remain off index one.

For $i\ne j$, we have $p_i+p_j<1$ and (7) is strict on $e_i-e_j$. Thus both endpoint bounds are strict for every nonzero tangent. In (4) the minimizing matrices are nonzero since their entry multipliers are strictly positive. At least one has positive weight, so the bound is strict for each $s$. Integrating the positive continuous gap against a probability measure preserves strictness. $\square$

**Proposition 6 (singular Choi matrix).** For $d\ge2$, the channel $W(Z)=(\operatorname{Tr}(Z)I_d+Z^{\mathsf T})/(d+1)$ has zero quantum Doeblin coefficient by the characterization in [6], equation (III.13), yet for every mixture in (2),
$$
 \eta_g(W)=\frac{1}{3(d+1)}.                                    \tag{8}
$$
*Proof.* In a fixed orthonormal basis let $S$ swap the two tensor factors. The unnormalized Choi matrix $\sum E_{ij}\otimes W(E_{ij})=(I+S)/(d+1)$ is positive of rank $d(d+1)/2$ and nullity $d(d-1)/2$. Thus $W$ is completely positive. It preserves trace and has floor $1/(d+1)$, attained on pure inputs. The residual at this floor is transposition. No indecomposable residual is needed or exhibited.

For $R_\omega(Z)=\operatorname{Tr}(Z)\omega$ with any state $\omega$, a decomposition $W=\lambda R_\omega+(1-\lambda)\Lambda$ with $0<\lambda\le1$ and $\Lambda$ a quantum channel would give $J(W)\ge\lambda I\otimes\omega$. But $P_-=(I-S)/2$ annihilates $J(W)$ and $\operatorname{Tr}[P_-(I\otimes\omega)]=(d-1)/2>0$ since $\operatorname{Tr}[S(A\otimes B)]=\operatorname{Tr}(AB)$. Thus no positive weight is possible. Even for Hermitian $H$, $J(W)\ge I\otimes H$ forces $(d-1)\operatorname{Tr} H\le0$ by the same test.

Transposition is an isometry in (2). In the conjugate frame the eigenvalues agree and the entries of a Hermitian tangent are conjugated. Thus $W=D_{1/(d+1)}\circ(\cdot)^{\mathsf T}$ has the coefficient of $D_{1/(d+1)}$ since transposition is an involution. Proposition 5 gives (8). At $d=3$ this is $1/12$ as a supremum, with three zero Choi eigenvalues. $\square$

**Comparison with replacer bounds.** The completely positive (CP) replacer estimate $1-q$ of [1] gives one directly on $W$. Precomposing with transposition $T$ preserves the coefficient and gives $W\circ T=D_{1/(d+1)}$. Its Choi matrix is $(I+|\Omega\rangle\langle\Omega|)/(d+1)$ for $\Omega=\sum_i e_i\otimes e_i$, giving $q=d/(d+1)$ and the bound $1/(d+1)$, three times (8). Conversely a faithful nonuniform replacer has $q=1$ but $C_d(\lambda_{\min})>0$. For CP order and trace contraction see [6], Proposition III.3 and Lemma III.2.

## 6. Relative entropy and comparison

**Proposition 7 (relative entropy).** For faithful states let $D(\rho\Vert\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$. Under Theorem 1,
$$
 D(\Phi(\rho)\Vert\Phi(\sigma))\le C_d(\delta)\,D(\rho\Vert\sigma).  \tag{9}
$$
We assert (9) for faithful pairs only. The constant is optimal for $d\ge2$.

*Proof.* Put $X=\rho-\sigma$, $R_t=\sigma+tX$, $h(t)=\operatorname{Tr} R_t\log R_t$ and $B_u=(R_t+uI)^{-1}$. The formula $\log R_t=\int_0^\infty((1+u)^{-1}I-B_u)\,\mathrm d u$ follows by diagonalization. Since $R_t\ge mI$ for the smaller endpoint minimum eigenvalue $m>0$, the derivative $B_u X B_u$ of $-B_u$ has norm at most $\|X\|/(m+u)^2$. Its next derivative $-2B_uXB_uXB_u$ has norm at most $2\|X\|^2/(m+u)^3$. Both bounds are integrable, uniformly in $t\in[0,1]$. By cyclicity and $\int_0^\infty R_tB_u^2\,\mathrm d u=I$,
$$
 h'(t)=\operatorname{Tr} X(\log R_t+I),\qquad h''(t)=\int_0^\infty\operatorname{Tr}(XB_uXB_u)\,\mathrm d u .
$$
In a density eigenbasis the weight of $|X_{ij}|^2$ in $h''$ is
$$
 \int_0^\infty\frac{\,\mathrm d u}{(x+u)(y+u)}
 =\frac{\log x-\log y}{x-y}=\int_0^1 w_s(x,y)\frac{2\,\mathrm d s}{(1+s)^2},
$$
with value $1/x$ on the diagonal. For the last equality integrate $1/((1-v)x+vy)$ on $[0,1]$, reflect the second half and set $v=s/(1+s)$. This is the Bogoliubov--Kubo--Mori (BKM) mixture. See also [9], Example 1. Taylor's formula gives $D(\rho\Vert\sigma)=h(1)-h(0)-h'(0)=\int_0^1(1-t)h''(t)\,\mathrm d t$. For these faithful pairs, apply the pointwise form of (1) with that BKM measure along the segment and integrate. The output segment is faithful by the floor. For the binary witness at $\rho=I_2/2$, the input divergence $D(\rho+tX\Vert\rho)$ is $t^2 g_{\mathrm{BKM},\rho}(X)/2+o(t^2)$ and similarly at the output. The ratio tends to the value in Section 4 as $t\to0$. $\square$
**What improves.** In (6) let $b\uparrow\delta$. The first two estimates follow from (2) using $q_i\ge ap_i$ and $q_i\ge(a+b)p_i$ respectively, since $p_i\le1$.
$$
\begin{array}{lcc}
 \text{Information used} & \text{Upper bound} & d=3,\ \delta=1/4\\ \hline
 \text{Positive residual and scaling} & r & 1/4\\
 \text{Single eigenvalue} & r^2/(r+\delta) & 1/8\\
 \text{Trace and pairs of eigenvalues} & r^2/(r+2\delta) & 1/12
\end{array}
$$
Scaling alone gives strict contraction. The square $r^2$ fails here since $1/16<1/12$.

**Where the constant was known.** Gu and Polyanskiy [2], Proposition 40, equation (231) on p.~813, give the classical Potts relative-entropy coefficient $d r^2/((d-2)r+2)=C_d(\delta)$. Their result yields (7) directly in the coupled case $a+db=1$, $d\ge2$. For $a=1-db>0$ compare $p+tx$ to $p$ under the Potts channel $p\mapsto ap+b\mathbf{1}$. The input and output coefficients of $t^2/2$ in relative entropy are $\sum x_i^2/p_i$ and $a^2\sum x_i^2/(ap_i+b)$. Their ratio is at most $a^2/(a+2b)$ for $x\ne0$. Division gives (7), including the test $e_i-e_j$ used for RLD. The zero vector is immediate, covering $d=1$ as well. Classical minorization and the commuting binary witness then give the classical floor result for every metric, since all reduce to Fisher on the diagonal.

## 7. What the estimate adds

**The step to matrices.** For $x,y>0$ with $x+y\le1$, Lemma 4 at arbitrary $a,b>0$ applied to $x,y$ and any positive remainder gives $(a+2b)w_s(ax+b,ay+b)\le w_s(x,y)$ via (3), the pair-sum bound and $e_i-e_j$. For channel monotonicity see Temme et al. [7], Theorem 4. For positive maps Lemma 3 combines the RLD precedent [3], Kadison's inequality and Lemma 2. We claim no priority for Lemma 2, a splitting of the kernels in [9] and [4], or the monotonicity corollary. Our contributions are the exact endpoint maximum and the sharp upper bound in (1) for noncommuting tangents. The extremizer is classical.

**Which contraction coefficient?** Hiai and Ruskai [4], Theorem 6.1, give Proposition 5 for $d=2$ by the squared Bloch norm formula. Their Theorem 7.1 gives $\eta^{\mathrm{Riem}}_{\mathrm{BKM}}(\Phi)=\eta^{\mathrm{RelEnt}}_{\mathrm{BKM}}(\Phi)$ for every completely positive trace-preserving map. Müller-Hermes and Reeb [5], Theorem 1, establish relative-entropy monotonicity under positive trace-preserving maps.

Cao and Lu [11], Theorem 1, study tensorization of quantum $\chi^2$ contraction for specified reference states and selected kernels. Hirche and Tomamichel [12], Corollary 4.5, prove equality of coefficients for their different integral family of quantum $f$-divergences with operator convex $f$. Equation (1) maximizes a Riemannian ratio over all faithful base states. It does not assert that all metrics have the same coefficient for each channel.

The depolarizing relative-entropy estimate following Theorem 7.2 of Hirche, Rouzé and Stilck França [13] fixes the invariant state as reference. Here both states may vary in (9). We include Propositions 5--7 as elementary consequences for completeness, without a separate novelty claim.

**Why the endpoints matter.** Theorem 4.4 of [4] bounds the $x^{-1/2}$ metric coefficient for channels by trace contraction. Remark 6.5 there gives RLD coefficient one with trace coefficient below one, without our floor. For examples with a floor in both orders see the reader guide. By [4] bounds for extreme kernels pass to mixtures. Eriksson [1], Theorem 4.1, proves convexity for projective classical-to-quantum maps and harmonic convexity for nonconstant quantum-to-classical maps. Lemma 2 needs neither.

**Relation to Eriksson.** Theorem 7.1(b) of [1] bounds contraction by $1-q$ for a faithful replacer of weight $q$ with a channel as residual. A positive definite Choi matrix gives $q=d\lambda_{\min}(J(\Phi))$. Section 9, [Problem 2](https://github.com/lluiseriksson/petz-choquet-contraction-hiai-ruskai-lean4/blob/7f939fcf3f4c4fea8003634de12f366c03145321/paper/main.tex#L869), gives the positive minorization and asks “does $\Phi(\mathcal D_n) \subset \mathcal D_d^+$ alone (without $J(\Phi)>0$) imply $\sup_{\kappa\in\mathcal K}\eta_\kappa^{\mathrm{Riem}}(\Phi)<1$ across non-BKM Petz kernels (in particular $\kappa_0$)?” Theorem 1 answers yes. The continuity question remains separate. Our comparison for this precise uniform statement is limited to [9], [4] and [1]. We do not assert historical priority.

**Disclosure.** Numbering follows the arXiv versions listed, otherwise the cited editions. AI tools assisted with derivation, proofs and writing. We found [1] through AIRR. We share no authorship, project or code with it. AI tool overlap is unknown. This preprint has not undergone journal peer review.

## 8. Verification and limits

**Scope.** Lean proves Theorem 1 for (2) with the binary witness and ratios on nonzero traceless Hermitian tangents. Lemmas 2--4 use internal results in eigenbases. The public `lake build` checks the proof and reports axioms for fourteen statements. The author extracted the interface from the finished proof and ran the checks without external human review. Mathlib revision and proof SHA-256, respectively,

```
0df444a360eaa60ab8c11dca51a86af692955474
b61f46891a0fd59fb0428938234e4570013185b05b070be72e1c0822e84ff979
```
In namespace `Petz`, `mixed_iff`, `g_pos` and `g_frame` justify the integral formula, denominator and frame. The ratio set includes zero. With `petz_pointwise` and positivity, `bounded_contraction` bounds both supremum sets. Equation (1) uses `dimension_bound` and `sharp_contraction`. Strictness also follows from `floor_of_faithful`, `faithful_contraction` and the direct bound `uniform_on_tangents`.

The statement of `optimal_constant` gives one channel with equality of all supremal coefficients. Its proof uses the private `binary_sharp` to construct the common state $I_2/2$ and tangent $\operatorname{diag}(1,-1)$ before choosing a mixture.

Three targets are restated in `Examples.lean`, namely `dimension_three` (binary), `maximal_floor` and `interior_identity`. The classification, Propositions 5--7 and prior art are outside Lean. No auxiliary system, memory lifetime or circuit score is covered.

## References

1. L. Eriksson. [Convexity, Rigidity, Exact Spectra, and Weak-* Continuity of Petz Monotone Contraction Coefficients](https://doi.org/10.5281/zenodo.25276842). Preprint (2026). DOI 10.5281/zenodo.25276842.

2. Y. Gu and Y. Polyanskiy. [Non-linear Log-Sobolev Inequalities for the Potts Semigroup and Applications to Reconstruction Problems](https://doi.org/10.1007/s00220-023-04851-1). Commun. Math. Phys. 404 (2023), 769--831.

3. F. Hiai and M. Mosonyi. [Different quantum $f$-divergences and the reversibility of quantum operations](https://doi.org/10.1142/S0129055X17500234). Rev. Math. Phys. 29 (2017), 1750023. arXiv:1604.03089v4.

4. F. Hiai and M. B. Ruskai. [Contraction coefficients for noisy quantum channels](https://doi.org/10.1063/1.4936215). J. Math. Phys. 57 (2016), 015211. arXiv:1508.03551v1.

5. A. Müller-Hermes and D. Reeb. [Monotonicity of the Quantum Relative Entropy Under Positive Maps](https://doi.org/10.1007/s00023-017-0550-9). Ann. Henri Poincaré 18 (2017), 1777--1788. arXiv:1512.06117v3.

6. C. Hirche. [Quantum Doeblin coefficients: A simple upper bound on contraction coefficients](https://arxiv.org/abs/2405.00105v2). Extended version, arXiv:2405.00105v2. [Short version](https://doi.org/10.1109/ISIT57864.2024.10619667), ISIT (2024), 557--562.

7. K. Temme, M. J. Kastoryano, M. B. Ruskai, M. M. Wolf and F. Verstraete. [The $\chi^2$-divergence and mixing times of quantum Markov processes](https://doi.org/10.1063/1.3511335). J. Math. Phys. 51 (2010), 122201. arXiv:1005.2358v3.

8. D. Petz. [Monotone metrics on matrix spaces](https://doi.org/10.1016/0024-3795(94)00211-8). Linear Algebra Appl. 244 (1996), 81--96.

9. A. Lesniewski and M. B. Ruskai. [Monotone Riemannian metrics and relative entropy on non-commutative probability spaces](https://doi.org/10.1063/1.533053). J. Math. Phys. 40 (1999), 5702--5724. arXiv:math-ph/9808016v1.

10. R. V. Kadison. [A generalized Schwarz inequality and algebraic invariants for operator algebras](https://doi.org/10.2307/1969657). Ann. Math. 56 (1952), 494--503.

11. Y. Cao and J. Lu. [Tensorization of the strong data processing inequality for quantum chi-square divergences](https://doi.org/10.22331/q-2019-10-28-199). Quantum 3 (2019), 199. arXiv:1904.06562v2.

12. C. Hirche and M. Tomamichel. [Quantum Rényi and $f$-divergences from integral representations](https://doi.org/10.1007/s00220-024-05087-3). Commun. Math. Phys. 405 (2024), 208. arXiv:2306.12343v3.

13. C. Hirche, C. Rouzé and D. Stilck França. [On contraction coefficients, partial orders and approximation of capacities for quantum channels](https://doi.org/10.22331/q-2022-11-28-862). Quantum 6 (2022), 862. arXiv:2011.05949v4.
