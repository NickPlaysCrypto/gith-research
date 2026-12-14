# From a moving cut to exact coefficients

12 December 2026 · Working derivations and finite checks · Overview · [Boundary laws](SPECTRUM.md)

## 1. What the jumps measure

Take the honeycomb graph with $B_{ij}$ joined to $A_{ij},A_{i+1,j},A_{i,j+1}$. A matching of size $k$ has weight $z^k$. All A sites stay. Keep B sites with $si+j>0$. On the line of equality include $i<0$ on the left and $i>0$ on the right. At slope $s$ let $x_s,y_s$ be the probabilities of leaving $A_{10},A_{01}$ free and set $J_s=x_{s^-}-x_{s^+}$.

The earlier direction argument gives, with $h$ the bulk log partition function per vertex,
$$
 F=e^{2h}=1+z(1+x_s+y_s),\qquad q=1/F,\qquad J_s=J_{1/s}.
$$
Indeed insertion gives $F$ for every cut, and exchange of the coordinates swaps $x,y$ and reverses the limits. Translation at $0+$ gives $x_0=1-zq$. This yields the telescoping target
$$
 D(z)=\sum_{s\in\mathbb Q_{>0}}J_s(z)
 =3+1/z-2zq-1/(zq).
$$
Section 5 below supplies another proof of the summation step. At $z=1$ the answer is $h=\tfrac12\log F$, where $F+2/F=4-D$ and $F>\sqrt{2}$ by insertion. Finding the sum independently of $h$ remains the issue.

Use representatives $s=a/m\le1$ in lowest terms. Count them twice except for $1/1$. Write $d=2m-1$. We use **excess** $r$ to mean degree $d+r$ relative to the first nonzero Taylor coefficient at $z=0$. The same indexing will later apply to a different expansion parameter. Raw Taylor sums at $z=1$ are never needed.

## 2. Which Fourier information was missing

The earlier scalar model got the leading count. The previous path calculation, §6 already showed the next coefficient needs height above the cut. Here we encode both edge losses in two marked shift operators and extend the test by one further order using connected clusters.

Take $0<a<m$, $b=m-a$. Restore the two endpoint B sites temporarily. A shortest path from $B_0$ to $B_{m,-a}$ has $m$ columns. Its steps between B sites are $(1,0)$ or $(1,-1)$, giving score steps $+a,-b$. The score starts and ends at zero and stays strictly positive in between. Rotating after the unique minimum gives $N=\binom ma/m$ words, since the pre-step scores are distinct modulo $m$. This is [rational Catalan enumeration](https://dmtcs.episciences.org/articles/2355/download#page=5).

On the Hardy basis $e_h=w^h$, $h\ge0$, let $U e_h=e_{h+1}$. Use $U^a,(U^*)^b$ as steps with the projection onto positive heights after each intermediate step. Project back to zero at the end. In particular, $U^* U=1$ while $UU^*=1-P_0$. A full-circle scalar multiplier forgets this distinction. Define the diagonal test $P_{>c}=U^{c+1}(U^*)^{c+1}$. For a path with heights $h_0,\ldots,h_m$ mark
$$
 p=\sum_{i=0}^{m-1}{\bf1}_{h_i>b},\qquad
 R=\sum_{h_{i+1}<h_i}({\bf1}_{h_{i+1}>a}+{\bf1}_{h_{i+1}>m}).
$$
Insert $\exp(\alpha P_{>b})$ before either step and $\exp(\beta(P_{>a}+P_{>m}))$ after a downward step. Derivatives at zero give the sums of $1,p,p^2,R$ using only height and time. The projections and shifts do not commute. height.py implements the four derivative updates without enumerating the words.

### Loss counts

Remove the endpoint B sites again. Delete all vertices of the internal path from the strict half-plane graph. Write $I$ for the number of lost incident edges and $L$ for the number of lost unordered pairs of distinct adjacent edges. Then
$$
 I=3m-2+p,\qquad L=6m-2a-2+4p+R.
$$
The A site in the next column has degree $1+{\bf1}_{h_i>0}+{\bf1}_{h_i>b}$. All $m-1$ internal B sites have degree three. Subtract the $2m-2$ doubly counted edges to get $I$. Pairs centered on path vertices contribute $4(m-1)+2p$. Each of the $p+1$ exterior B neighbors supplies two more pairs. For an internal B reached by an up step, its exterior A neighbor has two remaining edges. There are $m-a$ such steps. After a down step the other two B scores are $h_{i+1}-a$ and $h_{i+1}-m$. The last step contributes zero to these tests. No exterior neighbor touches two path sites, by shortest length and absence of four-cycles. This proves the second formula.

The three coefficients at $d,d+1,d+2$ contributed per shortest path are
$$
 1,\quad -(2I+3),\quad 2I^2+7I+2L+12.
$$
Add $\binom{m-1}{a+1}+\binom{m-1}{a-2}$ **once** to the last total, taking invalid indices as zero. This counts paths of two extra edges. Such paths have one column with an additional vertical step, resulting in vertical displacement $1$ or $-2$ there. In a column the ascent follows an east step and a descent follows a southeast step to avoid immediate backtracking. The intermediate heights are valid when the column endpoints are valid. Cyclic rotation puts the unique minimum at the start and cancels the choice of exceptional column. The coefficient calculation is the specialization of equation (9) in the earlier proof, with the marked expression for $L$ supplied here.

At $2/5$ there are two shortest paths with $p=1,2$, giving $I=14,15$. Their first corrections are $-31,-33$. Averaging gives $-32$ where the earlier scalar model gave $-31$. Including the next sections,
$$
 J_{2/5}=2z^9-64z^{10}+1196z^{11}-17142z^{12}+O(z^{13}).
$$
The diagonal $m=1$ is exceptional. A second tied cell already enters at $d+2$. Section 4 covers it without a separate fitted parameter.

### Why a quantum area marker alone fails

For fixed step counts the sum of pre-step heights is an affine function of the inversion count. Indeed it equals $a m(m-1)/2-m\sum_{i\in D}(m-1-i)$ for zero-based down-step positions $D$. Any two-letter quantum plane with a scalar commutation factor assigns equal weight after normal ordering to words with the same counts and inversion number. Here are exact paths, listed by heights including both zeros.

| Slope | Heights | Height sum | $p$ | $R$ |
|---|---|---|---|---|
| $5/8$ | 0,5,2,7,12,9,6,3,0 | 44 | 5 | 3 |
| $5/8$ | 0,5,10,7,4,9,6,3,0 | 44 | 6 | 2 |
| $3/8$ | 0,3,6,9,4,7,10,5,0 | 44 | 4 | 2 |
| $3/8$ | 0,3,6,9,12,7,2,5,0 | 44 | 4 | 1 |

At $5/8$ the first path corrections differ by two despite equal area. At $3/8$ even matching area and $p$ does not recover the next correction, since $L$ differs by one. This excludes a pathwise scalar-area explanation. An aggregate identity or a model carrying additional operators could survive.

## 3. A fourth coefficient from three-edge clusters

Here is an additional check of the physical weights. For any internal simple path $P$, let $K$ count lost three-edge simple chains and $T$ count lost three-edge stars. These counts are differences between the graph before and after deleting $P$. For a triangle-free graph, the chain count is $\sum_{uv\in E}(\deg u-1)(\deg v-1)$ by its central edge, and the star count is $\sum_v\binom{\deg v}3$. In an infinite graph take only the local differences.

Put $W_P=Z(G-P)/Z(G)$. Through order three,
$$
 \log W_P=-Iz+(I/2+L)z^2-(I/3+2L+K+2T)z^3+O(z^4).
$$
To verify this, expand the log of the matching polynomial at zero. Each single edge contributes $1/3$ at degree three. For two touching edges the additional contribution is $[z^3]\big(\log(1+2z)-2\log(1+z)\big)=2$. For three distinct edges, inclusion-exclusion in their adjacencies gives one for two conflicts and two for three conflicts. Disconnected sets cancel. Subtraction gives the displayed signs.

The two port degrees in the strict graph are one and two. Every B child retains two neighbors, giving $F_1=1+3z-3z^2+11z^3+\cdots$. Its reciprocal starts $1-3z+12z^2-56z^3$. Define $A=-2I$, $B=I+2L$, $C=-2(I/3+2L+K+2T)$. For $m>1$ the cubic correction is
$$
 [z^{d+3}]J_s=
 \sum_{P\ {\rm shortest}}\left(C+AB+A^3/6-3(B+A^2/2)+12A-56\right)
 +\sum_{P\ {\rm two\ extra\ edges}}(-2I-3).
$$
Indeed these are the corresponding terms of $W_P^2/F_1$. Other signed families cannot yet enter, by the distances in §4. cubic.py counts clusters on actual paths. All 79 interior representatives through $m=16$ agree with both series algorithms, using 4,505 shortest and 66,016 longer paths. This check enumerates paths and uses no height compression for $K,T$. Output.


## 4. Exact algorithms for any fixed excess

**Pair expansion.** Put $\delta=(m,-a)$, $R_j=A_{j\delta+e_1}$ and $L_j=A_{j\delta+e_2}$. In $G_k$ keep all A sites, strictly positive B sites and $B_{j\delta}$ for $1\le j<k$. Write $M_p=Z(G-p)/Z(G)$ and $F_k=1+z(1+M_{R_0}+M_{L_0})$ in this graph. Define $C_G(p,v)=M_pM_v-Z(G-p-v)/Z(G)$ for distinct sites and $C_G(v,v)=M_v^2$. Deletion gives $C_G(p,v)=-z M_p^2\sum_{w\sim p}C_{G-p}(w,v)$ away from $v$. In particular the A-to-A terms are sums of $z^{\text{length}}W_P^2$ over simple paths. To compare the tie rules, expose the next tied B site on each side and translate the negative-side addition to the origin. The two denominators coincide by translation of the consecutive tie sets. The common $R_0,R_k$ contribution cancels. This is equation (3) of the earlier proof,
$$
 J_s=\sum_{k\ge1}\frac{z}{F_k}
 \left(C_{G_k}(R_0,L_k)-C_{G_k}(L_0,R_k)\right).
$$
Unrestricted graph distances between A sites are twice $\max(|i|,|j|,|i+j|)$ for displacement $(i,j)$. The minimum powers including $z$ are bounded below by $2km-1$ and $2km+3$. excess.py works directly with this identity.

**First differing site.** Subtract the two recursion trees directly at a common vertex,
$$
 M^- - M^+=-zM^-M^+\sum_{\rm children}(M^-_{\rm child}-M^+_{\rm child}).
$$
Take an absent child to contribute zero. Stop at the first differing B cell and use its signed present message. Repeated vertices are deleted in both trees. wall.py uses breadth-first distances to the union of reachable nonzero ties and works at negative activity before restoring signs. The nearest distance from $A_{10}$ is $d$. This method uses no pair identity or $F_k$.

At unit activity the first-hit unrolling converges too. On common sites rescale the difference by dividing by $w=(M^-M^+)^{1/3}$. The absolute row sum over common children is at most $1/2$ by Cauchy–Schwarz applied to the two rows $M^{4/3}M_i^{2/3}$, each of sum at most $2^{1/3}[M(1-M)]^{2/3}$. Both roots and already entered sites have at most two children. Terminal differences are taken directly. This does not imply that the activity expansion itself converges at one.

**Why keeping only the last $r$ vertices is exact.** Let $D(v)$ be the full-graph distance to a target set and $D_0$ the initial distance. Strip any initial prefactor and allow total degree $D_0+r$. At step $i$, the available excess is $e=D_0+r-i-D(v)$. A move to $v'$ consumes $1+D(v')-D(v)\ge0$, here zero or two by parity. At any later site $w$ after another $\ell$ steps, an ancestor $v_j$ with $j<i-r$ satisfies
$$
 \operatorname{dist}(v_j,w)\ge D_0-j-D(w)
 = i-j+\ell+e_w-r>e_w.
$$
A local message through degree $e_w$ cannot see the forgotten vertex, even at a terminal site. A continuation reaching it would also exceed the budget. Use the unrestricted graph so the distance works on both sides of the cut. In the pair algorithm reduce $r$ first by the extra cost of the chosen family. Memoizing position, suffix and excess therefore takes polynomially many states in $m$ at fixed $r$. A crude per-target bound is $O((m+r)^2(r+1)3^r)$ states before local series work. There is no assertion of a finite memory bound uniform in $r$.

Comparison · Raw coefficients · Selected direct recursions. Coprime representatives through 25 have $r=8$ through 9, $r=6$ through 16 and $r=4$ thereafter. The three larger probes are $13/31,21/55,58/137$ through excess $4,3,2$. The last begins at degree 273. Both implementations agree on 1,228 coefficients at 203 directions. Full versus shortened history agrees on 60 low-order values. Both methods use the same matching law and the memory lemma. Direct deletion checks help isolate shared errors.

## 5. An angular identity for spectral tests

Let $\Delta_s=\mu_{x,s^-}-\mu_{x,s^+}$ be the difference of the spectral probabilities in [the spectral note](SPECTRUM.md). At unit edge weights their support is $[0,8]$ or smaller. The vanishing of Taylor coefficients below $d$ says that $\Delta_s$ annihilates every polynomial of degree $<d$. Define
$$
 b_{s,n}=2\int T_n(1-\lambda/4)\,d\Delta_s(\lambda)
$$
using Chebyshev polynomials. Then $|b_{s,n}|\le4$ and $b_{s,n}=0$ for $n<d$. For each $n$ only $O((n+1)^2)$ directions survive. For any $f(\lambda)=\sum_{n\ge0}c_nT_n(1-\lambda/4)$ with $\sum (n+1)^2|c_n|<\infty$,
$$
 \sum_s\int f\,d\Delta_s=\int f\,d(\mu_{x,0+}-\mu_{x,\infty-}).
$$
Indeed each polynomial moment sees a finite neighborhood and changes only at finitely many rational directions. Telescope each finite step function, then exchange sums by absolute convergence. This is a signed version of the gap-sum strategy of [Labourie and Tan](https://arxiv.org/abs/1707.07441) for these tests. We make no claim of convergence of total variation norms of the measures or positivity of every jump.

Use the earlier activity substitution
$$
 z=\frac{\xi}{2(1-\xi)^2},\qquad
 J_s(z)=\frac{1-\xi}{1+\xi}\sum_{n\ge d} b_{s,n}\xi^n.
$$
This follows from the Poisson kernel with cosine $1-\lambda/4$. For $z=1$ one has $\xi=1/2$. In particular the angular sum organized by **excess $n-d$** now converges absolutely at the target. Omitting all excesses above $K\ge0$ costs at most
$$
 \frac43\,2^{-K}\sum_s2^{-d}
 \le\frac{34}{27}2^{-K}.
$$
There is one diagonal direction and at most $2(m-1)$ others at each height $m>1$, giving $\sum_s2^{-d}\le1/2+4/9$. Omitting all heights above $M\ge1$ costs at most $\frac{32}{9}(M+\frac13)4^{-M}$ by the same geometric sum. The linear change of basis only needs Taylor coefficients through $d+r$ to get $b_{s,d+r}$.

thermal.py checks all 25 transformed totals against a distinct bulk moment calculation and uses each row up to the highest available degree, including earlier direct data. It obtains $D(1)=0.1743563275103813$ with error below $2.622\cdot10^{-6}$ conditional on those inputs. Exact fractions · Layer sums. The previous direct enclosure is much narrower. The advantage here is a rigorous way to pass from fixed excess to the physical point. Computing all those layers cheaply is still open.

## 6. What survives ordering the directions

Assign noncommuting letters $A,B$ to two scalar measurements of each jump. Let $V_s$ be that linear combination and consider $P(\epsilon)=\prod_{s\uparrow}\exp(\epsilon V_s)$. Use finite coefficient support or symmetric height cutoffs with absolutely summable weights. When $V_s=V_{1/s}$, reflection makes the list a palindrome. Therefore $P(-\epsilon)=P(\epsilon)^{-1}$ and $\log P$ has no even orders, as in [symmetric splitting methods](https://arxiv.org/abs/2401.01722). This depends on the chosen symmetric markers.

Take $V_s=[z]J_s\,A+J_s(1)B$. Only the diagonal contributes $A$. With $p=(D(1)-J_1(1))/2$, the product becomes $e^{\epsilon pB} e^{\epsilon(A+J_1(1)B)}e^{\epsilon pB}$. Direct expansion of the logarithm gives
$$
 [\epsilon^3 AAB]\log P=\frac{p}{6}=\frac{D(1)-J_1(1)}{12}.
$$
The exact test bounds this above $0.0027$ using the saved cut bounds. At the two activity degrees $(1,3)$ and $(5,9)$ the corresponding coefficients are $1/6$ and $31926489203/3$. The second pair samples several directions. Neither test implies consistency of a scattering diagram. The first cubic number itself contains the unknown total, so it supplies a constraint on a proposed factorization, not a separate evaluation.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
