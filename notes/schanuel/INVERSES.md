# Ratios from an inverse exponential function

For each integer $n\ge2$ let $u_n>0$ solve $(1+u_n^2)e^{u_n}=n$. The left side starts at one and increases strictly to infinity on the positive real axis. Define $A_n=u_{n+1}/u_n$. The rational interval check gives

$$
 A_2=1.448322675975496258024507942266300534\ldots,\qquad
 A_3=1.209050963548416534862904005790127320\ldots.
$$

**Using the same complex Schanuel theorem, all $A_n$ together with both [relative blackbody widths](README.md) are algebraically independent over $K_1$.** In particular no finite construction starting with algebraic numbers and using algebraic operations, exp, log and arbitrary branches of ordinary Lambert $W$ can give any one of them. The individual $u_n$ are already transcendental by Hermite–Lindemann. That argument alone gives no such conclusion for their ratios.

## A general criterion

Use the fields $K_m$ defined in [the main note](README.md). For $R\in\overline{\mathbb Q}(X)^\times$ let $h(R)$ be the larger of its numbers of distinct finite zeros and distinct finite poles, counted after cancellation. Take a finite tuple of nonzero solutions $x_j$ of $e^{x_j}=R_j(x_j)$ with $h(R_j)>m$ for all $j$. Then

$$
 \operatorname{trdeg}_{K_m}K_m(x_1,\ldots,x_n)
 =\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{x_1,\ldots,x_n\}.
$$

Indeed, retain a rational basis from the tuple. The discarded coordinates do not enlarge the field. The basis is algebraically independent over $\overline{\mathbb Q}$ by (SC), since each exponential is rational in its own coordinate. Repeat Section 3 of the main note with $B$ initially empty and the basis in place of $Y$.

Only the integral extension step needs a change. In its notation choose the sign of $t=e^{\pm w}$ so that

$$
 t^N=C\left(\frac{U(X)}{V(X)}\right)^k
$$

for coprime $U,V\in L[X]$, $C\ne0$, $k>0$ integral and $U$ having more than $m$ distinct roots. The sign chooses zeros or poles, allowing for the sign of the exponent of $R_j$. If needed reverse the implicit equation. Put $v=V^k t$. Then $v^N=CU^k V^{k(N-1)}$, so $v$ is integral over $L[X]$. Multiplying the implicit equation by $V^{ks}$ shows $v$ divides $V^{ks} g(aX+b)$ in $L[X,v]$. The prime contraction argument at each root of $U$ now forces $g(aX+b)$ to vanish there since $V$ does not. This contradicts the defining bound for $K_m$. All other steps are unchanged. In particular any single nonzero solution with $h(R)>0$ first belongs to $K_{h(R)}$.

For example, this answers the algebraic-parameter case of [a question about quadratic factors and Lambert W](https://mathoverflow.net/questions/463537/solution-to-a-et-t-r-1t-r-2-with-lambert-w-function-where-r-1-r-2). For distinct algebraic $r_1,r_2$ and nonzero algebraic $a$, every **nonzero** solution of $e^x(x-r_1)(x-r_2)=a$ lies outside $K_1$, whether the roots are real or complex. Zero is possible if $a=r_1r_2$. For a repeated root, taking square roots instead reduces the equation to ordinary Lambert $W$.

## Why all the ratios work together

For fixed integer $d\ge2$ the same construction works for $u_{d,n}>0$ solving $(1+x^d)e^x=n$. To exclude the first rational dependence, write the new root as a linear form $L$ in its predecessors and clear denominators by $N>0$. The predecessors are algebraically independent by (SC), so

$$
 \left(\frac{n}{1+L^d}\right)^N
 = \prod_i\left(\frac{n_i}{1+X_i^d}\right)^{N q_i},
 \qquad L=\sum_i q_i X_i
$$

is a rational function identity. In a variable with $q_i\ne0$, comparison of pole orders gives $q_i=1$. The two monic degree-$d$ denominators then have the same simple roots, so their coefficients of degree $d-1$ show $L=X_i$. This would give $n=n_i$. The argument includes the start since a positive number is nonzero. The criterion gives independence over $K_{d-1}$.

Replacing a finite initial segment by its first term and its successive ratios is invertible by multiplication. The ratios are therefore algebraically independent over the same field. For $d=2$ all these ratios belong to $K_2$, whereas the two widths are independent even over $K_2$ by the main theorem. This proves the joint assertion.

[Work of Mantova and Zannier](https://arxiv.org/abs/1402.0685) considers existence of a generic solution over a finitely generated field. The criterion here treats specified branches over a field closed under arbitrarily many allowed steps. The proof is a written deduction. Its standing and novelty require independent review.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
