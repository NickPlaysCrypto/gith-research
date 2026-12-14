# What an endpoint measurement can distinguish

These six modules grew out of the honeycomb signed-transfer study. They separate algebraic identities, local inequalities and numerical inputs. Start with `import H1Methods`. The [examples](../../formal/lean-methods/Examples.lean) include an obstruction at slope 1/2, a normalized resolvent identity and a tail estimate.

## A test that survives a change in the transfer

The most useful extension is [RankOneTransfer.invariant](../../formal/lean-methods/H1Methods/RankOneTransfer.lean). Suppose a linear observation $\phi$ on a unital algebra satisfies $\phi(1)=1$ and
$\phi(XPY)=\phi(X)\phi(Y)$ for every $X,Y$. For example, in any finite dimension take the $i,i$ entry and $P=e_{ii}$. The module proves this example as `corner`.

Append the same factor $T=aI+bP$ to the ordinary transfer $V$ and marked insertion $B$. Compare two resolvents

$$
R=(I-azV)^{-1},\qquad S=(I-zVT)^{-1}.
$$

The argument requires two-sided inverse identities at the specified parameters. It uses no spectral assumptions. Define the count $G=\phi(R)$, signed current $H=\phi(RB-BR)$ and count loss $D=\phi(V)G-\phi(RV)$. Put primes on the corresponding observations for $S,VT,BT$. With $m=a+bG'$, `joint` gives

$$
(a+b)G'=mG,\qquad H'=mH,\qquad D'=mD.
$$

To see why the two signs behave alike, expand $S-R$ in both orders. The left mark uses $TS=aR+bRPS$. Applying the splitting rule after multiplication by $B$ gives $\phi(BTS)=m\phi(BR)$. The right mark uses $S=R+zbSVPR$ and $\phi(S)=1+z(a+b)\phi(SV)$. It gives $\phi(SBT)=m\phi(RB)$. Subtraction proves the current formula.

Over a domain with $a\ne0$ and $a+b\ne0$, $m$ cannot vanish. **The equation $H=cD$ holds if and only if $H'=cD'$.** When $a+b=1$ and both counts are nonzero, the normalized current is unchanged at the matched arguments. This rules out repairing a failed law by this update. It does not cover a general rank-one perturbation, a different mark, or evaluation at unmatched parameters.

[Rank-one inverse updates](https://nhigham.com/2020/09/29/what-is-the-sherman-morrison-woodbury-formula/) are classical. The specific step to reuse here is the simultaneous multiplier for both marked endpoints and the loss. Historical priority is unverified.

## Two states and the exact one-row identity

[SignedTransfer](../../formal/lean-methods/H1Methods/SignedTransfer.lean) uses the raw pair

$$
h_n=\phi(V^nB-BV^n),\qquad
d_n=\phi(V)\phi(V^n)-\phi(1)\phi(V^{n+1}).
$$

Both readouts are linear in $V^n$ and kill the identity. Any quadratic relation for $V$ makes every pair a scalar multiple of the first. This includes every two-state matrix by [Cayley–Hamilton](https://www.ee.iitm.ac.in/uday/notes/linalg/eig.html). A single nonzero minor $h_i d_j-h_j d_i$ rules out the model, even when a denominator vanishes.

[HoneycombStrip](../../formal/lean-methods/H1Methods/HoneycombStrip.lean) starts from the explicit ordinary column $C$, filled pair $U$ and marked pair $M$. Its readout is scaled to $\phi(1)=2\sqrt3$. For **every** $X=aC+bI$, the first pair for $V=UX,B=MX$ is exactly $(30,109)\det X$. Since $\det C=1$, taking $X=C^k$ keeps this pair fixed. For any nonnegative $k,n$, `count_pos` proves the denominator is positive and `normalized` gives

$$
\frac{h_n}{\phi(V^n)}=\frac{60\sqrt3}{109}
\left(\frac{\phi(V)}{\phi(1)}-\frac{\phi(V^{n+1})}{\phi(V^n)}\right).
$$

The period has $k+2$ columns. The matrix theorem has no fitted parameters. Identifying the strip with these matrices and taking an infinite-height limit are separate steps. In particular, the two disjoint slope-1/2 ratio bounds in the examples concern the plane.

## Three ways to use bounds

- [SignedBudget](../../formal/lean-methods/H1Methods/SignedBudget.lean) turns $\|x_{k+1}-x_k\|\le b_k-b_{k+1}$ and $b_k\ge c$ into absolute variation at most $b_n-c$ after step $n$. It proves convergence in every complete normed additive group. The real-valued `count_limit` consumes positive counts $g$, signed numerators $u$, a lower bound $c$ for the count ratios and the local test $|u_{k+1}g_k-u_kg_{k+1}|\le g_{k+1}^2-g_kg_{k+2}$.
- [MomentSquare](../../formal/lean-methods/H1Methods/MomentSquare.lean) implements the necessary [positive Hankel form](https://maths.qmul.ac.uk/~s_sodin/teaching/moment/clmp.pdf#page=11) for any positive measure on the real line with the specified finite moments. Under the 14 one-sided inequalities in `Box` for the nine unscaled jumps $m_i=J_{1/(i+1)}$, `exclusions` rules out such a measure separately for prefixes starting at indices 0, 1 and 2. The square tests use coefficients $(2,-29,100)$, $(20,-500,2900)$ and $(-54,2170,-27900,115000)$. Signed mixtures and general finite recurrences remain possible.
- [CommonZero](../../formal/lean-methods/H1Methods/CommonZero.lean) assumes $|F|>16/5$, $\sum J_i=4-F-2/F$, $|A_i-1|\le23/100$, $\sum|B_i|\le429/250$ with summability, and $(K_i-J_i)A_i=(1-Fz)B_i$. For $|z|\le5/16$, the sum defining $\Theta=1-4z+2z^2+z\sum K_i$ converges. The cofactor differs from one by at most $799/896$. Hence $|1-Fz|\le(896/97)|\Theta|$. If $|t-\Theta|\le\epsilon$, then $|z-1/F|\le(280/97)(|t|+\epsilon)$. With the hypotheses throughout the disk there is exactly one zero. If the derivative exists there, its modulus is at least $97/280$.

The lattice sum rule, error budgets, numerical enclosures and differentiability still require independent proofs. No module evaluates the plane entropy in closed form.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
