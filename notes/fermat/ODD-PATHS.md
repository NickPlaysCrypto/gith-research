# A way to preserve two odd power conditions on one small vector

11 December 2026 · [Previous 16-coordinate experiment](NORM48.md) · Receipts · Joint checker

**The most useful follow-up is a 24-coordinate construction for the complementary branch.** We found a 101-bit prime with the right power of two in the order of 2, with 5 and 7 removed from that order, and with $q\equiv2\bmod3$. We reconstructed a single small vector for it and derived two linear conditions on changes to that vector. A second 100-bit prime produced by those changes kept both odd power conditions. It lost the high power of two in $q-1$. Restoring that congruence with a single parameter made the norm 900 bits long.

No tested candidate divided $F_{33}$. We established no new Fermat prime, no change to the contiguous coverage ledger, and no increase in the probability of discovering factors. The written deductions below are for independent review. The numerical checks are separate from Lean and carry no claim of priority.

## What changed since the previous reading

We returned to the local collection after the [first survey transfer](LINES.md). This time the folder contained **356 files** including all 345 Lean snapshots, an Apache license, three CSVs, three Markdown files, the HTML view, the standalone Lean and Python extensions and their verification log.

We screened the 3,093 entries in the index. The 128 direct problems, 82 prime-factor problems, 68 prime-parameter problems and 67 related examples coincide with the 345 method records. The other 2,748 rows provide screening metadata only. All 345 IDs occur in both Markdown indexes and the HTML view. Every snapshot matched the raw SHA-256 in the path CSV. We searched the proof texts and read the relevant sections of the strongest leads. We did not recompile 345 external proof modules or certify every proof. At survey time only 164 ordinary checkout files were marked identical to the snapshots, so the pinned versions matter.

We checked the recorded hashes for `PrimeLifts.lean` and `check_prime_lifts.py` and reproduced the Python part of `prime-lift-checks.txt` exactly. The standalone Lean file contains 13 theorems. Its supplied verification log is evidence about that file, separate from our work. In particular, the full descent classification in the supplied analysis is a written argument.

| Source at the recorded revision | What carried over | Decision |
|---|---|---|
| [MO 171797](https://github.com/lefttosolve2/open-math-agents/blob/d1fcd0fda895bb84847d7157e965edd1c4992c31/proofs/mo-171797.lean#L21-L28) | Adjoin a root while keeping another root unavailable. The original problem is over a function field. | Check which odd power characters our current field can actually distinguish. |
| [A374365](https://github.com/lefttosolve2/open-math-agents/blob/ca24dc56abb8c54d830bf85bd897142018094fd8/proofs/oeis-a374365.lean#L8-L13) and [MO 257733](https://github.com/lefttosolve2/open-math-agents/blob/0145f7853f934f93b6351168bba566df7fad6d55/proofs/mo-257733.lean#L9-L26) | Group coefficients at a root of unity, then use a finite field to identify powers. | Turn the odd character into a table on coefficient parities and a derivative at 1. |
| [A138227](https://github.com/lefttosolve2/open-math-agents/blob/5cf26ee9477f9a300109fd835cc9563edd8e5189/proofs/oeis-a138227.lean#L10-L15) and [A339532](https://github.com/lefttosolve2/open-math-agents/blob/a4fff2e70f6e3ad05d137295c77f0c5c15e1555a/proofs/oeis-a339532.lean) | Lifting and Wieferich behavior change a power character. | Identify exactly when the derivative correction disappears. |
| [A397683](https://github.com/lefttosolve2/open-math-agents/blob/d9eec28ad051f9f62a36c48c4808a43ebd99365e/proofs/oeis-a397683.lean#L3-L16) | Separate group factors and test them on the same element. | Measure 3, 5, 7, 11 and 13 jointly on the same primes. |
| [A145552](https://github.com/lefttosolve2/open-math-agents/blob/b05b5353679215d7171ae5a8b911c825f4d10144/proofs/oeis-a145552.lean) | Use primes inert in the Eisenstein integers. | Work at $q\equiv2\bmod3$ using fifth and seventh roots instead of requiring a cubic representation. |
| [A089587](https://github.com/lefttosolve2/open-math-agents/blob/b6f28ba3531178a2787174e2fc70e1c7c0b0691e/proofs/oeis-a089587.lean) and the supplied extensions | Reverse an odd cycle and preserve the data of a successful witness. | Keep the order data. A CRT competitor built from known factors gives no new way to find them. |
| [A294074](https://github.com/lefttosolve2/open-math-agents/blob/e61eca110d9e393209801fda6620757db15af78b/proofs/oeis-a294074.lean), A363796 and A088276 in the supplied extensions | Reverse a congruence, preserve all exceptions, lift a finite cover. | Reverse from a successful prime to its coordinates, then change the coordinates. A finite fixed divisor cover cannot handle infinitely many pairwise coprime Fermat numbers. |

The nine primary method groups also include valuation arguments, binomial and prime-power sums, growth estimates, finite witnesses and arithmetic progressions. A recurring obstruction is that the binomial results lift at a *known* prime, while our missing prime is the unknown. The Aurifeuillean factorization in [A242076](https://github.com/lefttosolve2/open-math-agents/blob/2d1983793a9bb97811975e5d510152a7b57ab418/proofs/oeis-a242076.lean) uses an exponent $2\bmod4$, whereas $2^{33}$ is divisible by 4. These checks helped select the route below.

## The exact target

Let $q=1+2^e k$ be prime with $e\ge35$ and $k$ odd. Write $\operatorname{ord}_q(2)=2^v u$ with $u$ odd, and $r=2^{2^{33}}\bmod q$.

- $r^k=-1$ is equivalent to $v=34$. We call this the sign condition.
- If $\ell\parallel k$, then $2^{(q-1)/\ell}=1$ means $\ell\nmid u$. A single test only removes one factor of $\ell$ when the valuation is larger.
- $q\mid F_{33}$ requires $r=-1$, equivalently $v=34$ and $u=1$.

Any composite $F_{33}\equiv2\bmod3$ has a prime factor $2\bmod3$. The [previous 48th-root generator](NORM48.md) gives prime norms $1\bmod3$. Working with 5 and 7 allows access to the other branch. No specific pair of odd divisors of $k$ is mandatory.

## An exact coefficient test for odd powers

This step uses [Eisenstein reciprocity, Spearman and Williams, pp. 169–170, equation (1.1)](https://people.math.carleton.ca/~williams/papers/pdf/142.pdf#page=2) in addition to the supplied proofs. Let $\ell$ be an odd prime and $f\in\mathbb Z[X]$ with $\pi=f(\zeta_\ell)$ of rational prime norm $q\ne 2,\ell$. Then $q\equiv1\bmod\ell$. Define

$$S=f(1),\qquad D=f'(1),\qquad W_\ell=(2^{\ell-1}-1)/\ell \pmod\ell.$$

Here $S\ne0\bmod\ell$. Define $c_\ell(f)$ by $(\pi/2)_\ell=\zeta_\ell^{c_\ell(f)}$. This is the product over the prime ideals above 2, so only the parity of the coefficients enters. With $z$ the image of $\zeta_\ell$ modulo $(\pi)$,

$$2^{(q-1)/\ell}\equiv z^{\,c_\ell(f)-W_\ell D/S}\pmod q.$$

**Derivation.** Multiplication by $\zeta_\ell^t$ with $t=-D/S\bmod\ell$ makes the derivative vanish modulo $\ell$. Expansion at 1 then gives a primary element, congruent to a rational integer modulo $(1-\zeta_\ell)^2$. Eisenstein reciprocity interchanges 2 and this primary element. Each prime above 2 has residue degree $h=\operatorname{ord}_\ell(2)$, and there are $(\ell-1)/h$ of them. The correction from multiplying by $\zeta_\ell^t$ is

$$t\,\frac{\ell-1}{h}\,\frac{2^h-1}{\ell}\equiv t W_\ell\bmod\ell,$$

by expanding $(2^h)^{(\ell-1)/h}$ modulo $\ell^2$. This proves the formula. Thus, for any fixed valid parity pattern, the test is the **linear congruence** $S c_\ell(f)-W_\ell D=0\bmod\ell$.

The checker enumerates all parities in the power basis. For $h$ as above it evaluates $f$ at one binary-field root $\xi^a$ per doubling orbit of exponents. It raises to $(2^h-1)/\ell$, reads the exponent relative to $\xi$, and multiplies that exponent by $a^{-1}\bmod\ell$ before summing. For 7 there are two orbits. Dropping either gives a different test.

| $\ell$ | Invertible parities | Parities with $c_\ell=0$ | $W_\ell\bmod\ell$ |
|---:|---:|---:|---:|
| 3 | 3 | 1 | 1 |
| 5 | 15 | 3 | 3 |
| 7 | 49 | 7 | 2 |
| 11 | 1,023 | 93 | 5 |
| 13 | 4,095 | 315 | 3 |

At a base-2 Wieferich prime such as 1093, $W_\ell=0$. The character then depends on the parity table alone. This observation does not make a degree-1092 norm economical.

## Forward search, then reverse the representation

Take $f=a+bX+cX^2$ with $a$ odd, $b,c$ even and $c=0$ for $\ell=5$. Then $\pi\equiv1\bmod2$, so $c_\ell(f)=0$. For a prime norm in the band, the fifth-power condition is simply **$b\equiv0\bmod5$** and the seventh-power condition is **$b+2c\equiv0\bmod7$**. These are sufficient and necessary in these families. They do not determine primality or the sign.

The forward search takes all positive odd $a<A$, all even $c$ with $|c|\le C$ and the unique even solution $b\bmod2^{35}$ of the norm congruence. Keep $|b|<A$. The sizes $(A,C)$ were $(2^{26},0)$ and $(2^{17},2^{14})$, respectively. Put $T_0=2$, $T_1=-b$ and $T_j=-bT_{j-1}-acT_{j-2}$. Taking the product over all $\ell$th roots, including 1, gives

$$(a+b+c)N(\pi)=a^\ell+c^\ell-T_\ell.$$

This follows by factoring the quadratic and using the two roots scaled by $c$. It extends to $c=0$ by polynomial identity. To solve $N(\pi)\equiv1$, subtract $a+b+c$ from the right side. At even $b$ the derivative is odd, since $c$ is even and the linear term contributed by $T_\ell$ is divisible by $c$. Newton iteration gives the unique even lift. The code works modulo $2^{64}$ and takes the low 35 bits. It explicitly verifies the lifted equation. The Python replay recomputes the integer norm by the recurrence, and uses an independent determinant for every counted signed prime.

| Family | Lifted rows | Distinct norms of 95–102 bits | With $\ell\parallel k$ | Selected by coefficient | Signed primes among eligible | Signed and selected |
|---|---:|---:|---:|---:|---:|---:|
| Fifth | 130,986 | 57,137 | 36,274 | 7,266 | 553 | 111 |
| Seventh | 8,236 | 6,001 | 4,459 | 650 | 114 | 18 |

Of the 129 distinct selected signed primes, 36 are $2\bmod3$. The two searches produced 2 and 1 selected signed primes at $e=38$, respectively. We retained negative controls and checked the equivalence on all 667 signed cases. The [strict cube split test](NORM48.md) certifies prime status after the sign test, since every prime divisor is then 1 modulo $2^{34}$ and the norm is below $2^{102}$. All distinct retained norms greater than one, even outside the bit band, failed the direct factor test using both $2^{2^{33}}$ and $4^{2^{32}}$. The searches reproduced the same sorted digest in a fresh build.

**The useful point** came from $(\ell,a,b,c)=(7,113855,54826,1126)$. Its $b+2c=57078$ is divisible by 7. Testing the fifth power separately also succeeded.

$$q_*=1466895147223832208891738849281=1+2^{38}\cdot5336533457825979745\equiv2\bmod3.$$

$$\operatorname{ord}_{q_*}(2)=2^{34}\cdot41\cdot151\cdot347\cdot15331\cdot4629461.$$

The remaining odd order is $152472384509313707=k/35$. The actual residue $936324655981715790776687119994$ differs from $q_*-1$. The fifth condition was discovered after generation. It is important to distinguish that coincidence from the seventh condition imposed in advance.

## The new route through 24 coordinates

Let $X=\zeta_5$, $Y=\zeta_7$. Choose a primitive 35th root $z=204491442606923737545121074630$ modulo $q_*$. Reduce the lattice of coefficient vectors vanishing at $(z^7,z^5)$ by exact rational lattice reduction, then test the norm of each short row. In the basis $X^iY^j$, $0\le i<4$, $0\le j<6$, we obtained the following matrix $V$. Rows increase with $i$.

~~~text
 -6   0  -4   6  -4   7
  6  -3  -4  -5  -1   5
  1   6  -6  -4 -14  -9
 11   2   6  -6  -5   3
~~~

The joint checker verifies the vanishing and the absolute norm $q_*$ by a 24 by 24 determinant. It computes the two relative norms by separate determinants over the cyclotomic rings. In increasing powers of $X$ and $Y$ they are

~~~text
g5 = (-8242274, -9616917, -41264500, -8916602)
g7 = (-399468, -286739, -450916, -213674, -44993, -100945)
~~~

Both have norm $q_*$ and give character exponent 0. This representation is a reverse construction from an existing hit. The next operation generates different norms.

### Two linear equations preserve the odd characters

Write $M_{ij}=X^iY^j(X-1)(Y-1)$ and take

$$V'=V+2\sum t_{ij}M_{ij},\qquad t_{ij}\in\mathbb Z.$$

The character exponents of the two relative norms remain zero precisely when

$$\sum_{ij} A_j t_{ij}=0\bmod5,\quad A=(4,2,2,4,4,2),$$
$$\sum_{ij} B_i t_{ij}=0\bmod7,\quad B=(1,0,2,6).$$

**Why this is linear.** For the fifth character take the norm over the six substitutions $Y\mapsto Y^a$. At $X=1$ the perturbation vanishes, so the value $S$ stays fixed modulo 5. Differentiating the product at 1 hits at most one perturbation, and the derivative of $X^i(X-1)$ there is 1 for every $i$. Thus the change in $D$ is linear and independent of $i$ for each $j$. Reduction by $\Phi_5$ does not affect these values modulo 5 because both $\Phi_5(1)$ and $\Phi_5'(1)$ vanish there. The factor 2 fixes every coefficient parity. Apply the coefficient formula. Interchanging roles gives the second equation. The checker computes both changes on all 24 unit moves. Each equation is surjective modulo its prime, so together they retain exactly one in 35 parameter classes over a complete system modulo 35.

For a prime norm this preserves both power characters. For any norm it preserves the two **formal exponents** computed from its relative generators. On a composite, the corresponding symbols can cancel among prime ideals. Both exact valuations in $q-1$, the sign and the final factor test remain separate.

**A new prime from the moves.** Set $t_{02}=t_{14}=t_{15}=t_{31}=-1$, all other entries zero. The sums are $-10,-7$. The resulting vector $V_1$ has prime norm

$$p=1200568796746086168561375582641\equiv2\bmod3.$$

The checker gives a Lucas certificate using base 3 and the full factorization of $p-1$. Both $5,7$ divide $p-1$ exactly once and $2^{(p-1)/35}=1\bmod p$. This was an exploratory selection among short moves. The prime fails immediately as an $F_{33}$ divisor because $v_2(p-1)=4$.

### The size problem is now explicit

Set $D_0=M_{04}-M_{00}$. Both linear changes vanish. The difference $N(V+2D_0)-N(V)$ is $2\bmod4$, so the directional derivative of the integer norm polynomial is odd. This parity holds at every point congruent to $V$ modulo 2, including $V_1$. Adding $2^jD_0$ for $j\ge1$ flips exactly bit $j$ while leaving lower bits unchanged. In particular, $N(V_1+2tD_0)\equiv1+2^{38}\bmod2^{39}$ has a unique solution for $t$ modulo $2^{38}$.

The least absolute representative $t=33184932456$ gives a **900-bit** norm. It also has $25\mid N-1$. At $t+3\cdot2^{38}$ the 1,012-bit norm has both desired odd valuations, is $2\bmod3$, and is divisible by 71. Neither divides $F_{33}$. This is a useful failure control. A single-coordinate lift solves the local equation but destroys the size advantage.

**Next experiment.** Work with changes of the form $2(X-1)^2(Y-1)^2H$. These make both first derivatives vanish automatically. They form a full-rank sublattice because multiplication by any nonzero element of this field is invertible over $\mathbb Q$. To retain more short moves, also use the larger lattice given by the two displayed equations. Start at $V_1$, reserve $D_0$ as the final correction and split the other moves into two sets. At a step $2^j$, the next $j$ norm bits depend linearly on the chosen changes, since all quadratic terms vanish modulo $2^{2j}$. Match sums of these derivatives in two lists while bounding the actual norm. At early stages prune conjugate duplicates and keep several short representatives per residue. Count success only for a different 95–102-bit prime satisfying the sign, both exact odd valuations and both character tests. Then test $r=-1$ directly. Benchmark against Gaussian lines with $5\parallel k,7\parallel k$. No large expansion of the search is warranted from these examples alone.

## What the earlier 74,325 primes say

We regenerated the orders using the previous parameters and checked each group's sorted SHA-256 and summary against the previous receipt. For each squarefree $d$ the denominator requires $\ell\parallel k$ for **every** $\ell\mid d$. The numerator requires $\gcd(u,d)=1$. We compared this to the single modular power $2^{(q-1)/(32d)}=-1\bmod q$ point by point. These samples overlap across rows.

| $d$ | Eligible | Pass |
|---|---:|---:|
| 3 | 36,255 | 12,113 |
| 5 | 32,349 | 6,513 |
| 7 | 12,911 | 1,877 |
| 11 | 5,727 | 518 |
| 13 | 5,113 | 399 |
| 35 | 5,713 | 149 |
| 385 | 480 | 2 |
| 1,155 | 443 | 2 |
| 15,015 | 42 | 0 |

The reverse checker takes the first 128 eligible primes in increasing order for each of 3, 5, 7, 11 and 13. For each pair it obtains a root $z$ by modular powering, reduces the lattice of polynomials vanishing at $z$, and requires an exact norm equal to $q$. The parity and derivative formula reproduced the **full residue** in all 640 cases. This is validation of the formula. Obtaining a generator this way already uses modular powers, so it cannot be counted as an independent fast predictor.

Two primes from the old step-225 search have $k/u=1155=3\cdot5\cdot7\cdot11$.

| Prime $q$ | Odd order $u$ |
|---:|---:|
| 49625163239208115266713026561 | $43\cdot3635060750281$ |
| 50589579854245460784049029121 | $159345298155341$ (prime) |

For each, the receipt contains four separate generators of the same norm. The short replay verifies the exact orders, including trial division of each remaining odd prime. The second row is a useful falsification case for any shortcut claiming that removing several small primes suffices. There is only one prime obstruction left and it is enormous.

### A promising rate difference failed to repeat

At $7\parallel k$ the original complementary lines appeared stronger than the step-225 lines. We fixed 12 further intercepts, indices 3 through 14, for each of eight bit sizes in each family. This adds 12,582,912 sampled positions. Both families used $e=38$. The holdout program also rechecked the original rows. It compares GMP and Montgomery residues, replays sieve survivors in base 4, checks the signed-prime counts and residue hashes, excludes duplicate signed primes and compares two seventh-power tests.

| Gaussian family | Initial pass rate | New pass rate |
|---|---:|---:|
| Step 225 | 640 / 4,980 = 12.85% | 2,412 / 17,041 = 14.15% |
| Complement | 733 / 4,595 = 15.95% | 2,255 / 15,603 = 14.45% |

The gap fell from 3.10 to 0.30 percentage points. Both new rates are close to $1/7$. No factor appeared. Use the complementary lines to cover a different residue class. These measurements give little reason to favor them for seventh powers. The rows are structured samples and the comparison was motivated by a previously observed discrepancy.

## Why the older field has a limit

Here is a precise scope for the intuition from MO 171797. Take $K=\mathbb Q(\zeta_{48})$, or $\mathbb Q(\zeta_{16})$ to allow the complementary branch. Let $d>1$ be odd and coprime to 6. Let $M/K$ be a fixed finite abelian extension containing $W=K(\zeta_d)$. Fix a Frobenius element of $M/K$ acting trivially on $W$. **Among prime ideals of $K$ with that Frobenius, the relative density for 2 to be a $d$th power in the residue field is $1/d$.** This is a statement about prime ideals ordered by norm, with ramified primes omitted. It applies also after omitting degree greater than one, a density-zero set.

For the argument put $E=W(2^{1/d})$. The valuation of 2 at a prime over 2 of $W$ is 8, since the odd cyclotomic part is unramified there. A $d$th root has valuation $8/d$, so the relative ramification index is at least $d$. Hence $[E:W]=d$. Its group is generated by multiplying the root by $\zeta_d$. Call this generator $\tau$. Coprimality of the conductors allows an automorphism over $K$ sending $\zeta_d$ to $\zeta_d^2$. Any lift conjugates $\tau$ to $\tau^2$. Thus $\tau$ itself is a commutator, so $E\cap M=W$. Over the specified Frobenius there are $d$ possible lifts in $EM$, precisely one restricting to the identity on $E$. This identity is equivalent to 2 being a $d$th power, because all $d$th roots of unity are already in the residue field. The fiber and the distinguished subset are conjugation-stable. [Chebotarev's theorem, MIT 18.785, Theorem 28.9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6) gives the ratio.

This includes fixed ray conditions on the older field, exact valuations encoded by finite cyclotomic extensions, and the [previous sign extension](LOCAL-ENTROPY.md). In particular, conditioning on those data alone cannot force the fifth and seventh power tests together. For $d=35$ the density is $1/35$. This argument does not describe primes along one polynomial line, estimates in a finite bit interval, or an evolving modulus. The 35th-root field changes the base and makes both characters accessible to reciprocity. It introduces a real cost in dimension and in the size of short representatives.

## Reproduce locally

From H1, the two short commands use Python 3.11 or later and its standard library. The remaining runs require a C++17 compiler, 64-bit GMP for the Gaussian controls and SymPy for the order reconstruction. The last command recreates a missing order cache without sieving, or checks an existing cache against the old digests. Use a fresh directory.

The receipt separates the original sample, the forward search and the held-out rows. The standalone joint checker uses explicit constants. All jobs were local. No remote job or external submission was started.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
