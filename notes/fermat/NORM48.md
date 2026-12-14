# Can short cyclotomic vectors find a factor of F₃₃?

11 December 2026 · [Original research list](HEXAGON.md) · [Previous 96-bit example](HEXAGON-NORMS.md) · Integer results · Vectors

**Use the vectors to study the mathematics. Use the ordinary sieve for contiguous coverage.** We generated a 100-bit prime directly from sixteen small coefficients that passes the required sign, cubic and fifth-power tests. Its remaining odd order is still $159275790092059627$. No tested value divided $F_{33}=2^{2^{33}}+1$. Its primality remains open in this work.

For examples satisfying all three tests, advancing Gaussian lines in steps selected modulo 225 was much faster. This concentrates the search on one possible type of divisor. A second family we tested covers part of the complementary class required by any composite $F_{33}$. None of the samples expands our ledger of contiguous searches. We did not check for overlap with external search projects.

## One prime that explains the gap

Write $q=1+2^{38}k$ with $k$ odd and $\operatorname{ord}_q(2)=2^v u$ with $u$ odd. For prime $q$ and $d\mid k$,

$$2^{(q-1)/(32d)}=-1\bmod q\quad\Longleftrightarrow\quad v=34,\quad u\mid k/d.$$

The exponent is $2^{33}k/d$. In a prime field the unique element of order two is $-1$. This proves both directions. The **sign** is the case $d=1$. A **cubic pass** adds $3\parallel k$ and $d=3$. A **joint pass** requires $3\parallel k$, $5\parallel k$ and $d=15$. An actual divisor needs $d=k$, or $u=1$ after the sign test. Other divisors can have different exponents in $q-1$ or omit 3 or 5 entirely.

In class 45, at index 4040359 of the first ten coordinates, the search produced

~~~text
 A = (25, -24, 32,  -8, 32, 0,  16, -16)
 B = (-16,-38, -8, -24,  0, 8, -40,   0)
 q = 656720937110358650157080248321
 k = 2389136851380894405 = 3 · 5 · 7 · 17 · 1338452017580333
~~~

This is a forward construction. The earlier 96-bit prime came from a Gaussian line and was subsequently expressed as a norm. Here the coefficients came first. Two different relative norm calculations give the same $q$. One gives $C=801610036770241$, $D=818880309238656$, $q=C^2-CD+D^2$.

Set $r=2^{2^{33}}\bmod q$. We get

$$r=358482906857427005354675892335\ne q-1,\qquad r^{k/15}=-1\bmod q.$$

For each $p$ in $\{7,17,1338452017580333\}$, $r^{k/(15p)}$ fails to be $-1$. Trial division proves those three factors prime. This gives the exact order

$$\boxed{\operatorname{ord}_q(2)=2^{34}\cdot7\cdot17\cdot1338452017580333}.$$

The short replay proves primality of $q$ using the sign. Every prime divisor is $1\bmod H$ for $H=2^{34}$. Since $q<H^3$, a composite must be $(1+Ha)(1+Hb)$ for positive integers $a,b$. Here $ab<H$ and $a+b\le ab+1\le H$, with equality to $H$ impossible since $q<H^3$. Thus the two digits of $(q-1)/H$ in base $H$ are $ab$ and $a+b$. The checker excludes that split by the quadratic discriminant. This argument also certifies every prime counted in our 95–102-bit band.

## Two reductions in the sixteen coordinates

The following are mathematical arguments for review. The finite certificates stand separately. No claim of priority or Lean verification is intended.

Take $\zeta=\zeta_{48}$, $\eta=\zeta^3$, $\omega=\zeta^{16}$, $L=\mathbb Q(\zeta)$ and $K=\mathbb Q(\eta)$. Represent $f=A+\omega B$, with $A,B$ polynomials of degree at most seven in $\eta$ and $\eta^8=-1$. We use $q=N_{L/\mathbb Q}(f)$. The [earlier construction](HEXAGON-NORMS.md) fixed all sixteen coordinates modulo 576 around a different point. We can separate the two local conditions.

### 1. One coefficient controls the sign

Take $A=1+8S$ and $B=2\eta+8T$. Subscripts start at zero. For prime norm $q\equiv1\bmod32$ we obtain

$$\boxed{2^{(q-1)/32}\equiv-(-1)^{T_4}\pmod q}.$$

The separate bit $T_0$ determines $q\bmod128$ through $q\equiv1+64T_0\bmod128$. We keep both bits even. Fourteen binary choices remain modulo 16 before the higher norm bits are imposed.

**Proof of the sign formula.** In $K$, $g=N_{L/K}(f)=A^2-AB+B^2$. Set $g_*=113^2+113\cdot62\eta+62^2\eta^2$. The seed certificate gives prime norm and sign $-1$. Its reduction modulo 16 is $1-2\eta+4\eta^2$. Expansion gives $g/g_*\equiv1+8T\bmod16$ at 2, since $g_*\equiv1\bmod2$.

Use the [local transfer argument](LOCAL-ENTROPY.md) in $K(\alpha)/K$ for $\alpha=2^{1/32}$. This extension is abelian of exponent dividing 16 since $\alpha^{16}=\sqrt2\in K$ and $\mu_{16}\subset K$. The discriminant of $X^{16}-\sqrt2$ excludes odd ramification. For a prime norm $p\equiv1\bmod32$ the arithmetic Frobenius multiplier on $\alpha$ reduces to $2^{(p-1)/32}$ at the prime. A multiplier of either sign is uniquely identified by that reduction.

By [Artin reciprocity in Milne's notes](https://mathweb.ucsd.edu/~csorense/teaching/math204B_W19/Milne_CFT.pdf#page=172), two products of odd generators agreeing modulo 64 have the same product of Frobenius elements. Indeed their quotient is locally a 16th power at 2. Take successive square roots at levels $j=6,5,4,3$, solving $y+2^{j-2}y^2=w$ by Hensel lifting for the square root $1+2^{j-1}y$ of $1+2^jw$. The local Artin image at 2 is trivial, the infinite places are complex and the product on a principal idèle is trivial.

Multiplication of $1+8w$ modulo 64 corresponds to addition of $w$ modulo 8. The eight explicit vectors in `BASIS` have rank eight modulo 2, hence form a basis modulo 8. For each such vector $b$ the checker verifies that $N_K(1+8b)$ is prime by trial division, is $1\bmod64$, and gives the sign $(-1)^{b_4}$ by integer exponentiation. Express $g/g_*$ modulo 64 as a product of those eight units to powers from 0 through 7. Its sign contribution is $(-1)^{T_4}$ since its additive coordinate reduces to $T\bmod2$. Multiplying by the sign of $g_*$ proves the formula. A small control with $T_4$ odd gives prime $32935428292609$ and sign $+1$.

For the low bit, $N_K(1-2\eta+4\eta^2)=65281$. Relative to this base, the perturbation of $g$ is $8w$ times the base with $w\equiv T\bmod2$. The trace in $K$ is eight times the constant coefficient. The linear contribution is $64T_0\bmod128$ and all higher terms vanish modulo 128, since the quadratic symmetric sum is divisible by 4 by the trace identity. The checker also enumerates all 65,536 patterns.

### 2. A linear equation for the cubic condition

Write $N_{L/\mathbb Q(\omega)}(f)=C+D\omega$. The chosen $f$ is 1 modulo 2, so $D$ is even. If $3\mid D$, then $q=(C-D/2)^2+27(D/6)^2$. For a prime $q\equiv1\bmod3$ this makes 2 a cube by [Gauss's criterion, Berndt and Evans p. 358](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10). To remove 3 completely from the order also require $q\equiv4,7\bmod9$.

Here is a way to impose the first condition before computing a large norm. Work in $R=\mathbb F_3[X]/(X^8+1)$, put $U=A+B$ and keep $U$ invertible. In the Eisenstein ring modulo 3, write $\omega=1+\epsilon$ with $\epsilon^2=0$. Taking the determinant of multiplication by $U+\epsilon B$ gives

$$C+D+\epsilon D=N_R(U)(1+\epsilon\operatorname{Tr}_R(B/U)).$$

Thus $3\mid D$ exactly when $\operatorname{Tr}_R(B/U)=0$. In this basis the trace is eight times the constant coefficient. For fixed $U$ this is **one nonzero linear equation on $B$**. One can simply choose $B=UV$ in $R$ with $V_0=0$ and put $A=U-B$. The relation concerns coordinates modulo 3. Short representatives satisfying the higher binary norm bits are a separate constraint.

There are 6,400 invertible $U$ among 6,561 possibilities. The checker enumerates them and verifies their inverses. Exactly one third of $B$ work for each, as $B=U$ has nonzero trace. Within all lifts modulo 9, multiplying $f$ by $1+3j$ permutes norm residues $1,4,7$ for $j=0,1,2$ because the degree is 16. Consequently two thirds of these lifts have $3\parallel q-1$. These proportions apply to complete residue systems. In our actual boxes, 1,579 of the 1,622 retained norms were coprime to 3 and the trace vanished for 538. We checked the identity on every retained unit. The forward worker used the sign condition, then checked the cubic and fifth-power tests after generation.

## How the search stayed small

The worker takes a class index $s$ and distributes the 14 bits of $10007s\bmod16384$ across all coefficients in order except $B_0,B_4$. Each bit chooses whether to add 8 to that coefficient of $1+2\eta\omega$. Center the residues modulo 16 in $[-8,7]$ and add $16j$ for $j=-2,-1,0,1,2$ independently. Every coefficient has absolute value at most 40. There are $5^{16}$ positions per class. We require $q\equiv1+2^{38}\bmod2^{39}$.

**Low-bit sieve.** Let $o$ be the bottom corner of the box and $P$ the absolute norm. Split the digits into $x$ on all eight $A$ axes plus $B_6,B_7$, and $y$ on $B_0$ through $B_5$. Modulo $2^{15}$,

$$P(o+16x+16y)\equiv P(o+16x)+P(o+16y)-P(o)+2048\,x^\mathsf{T}My.$$

Compute $M$ modulo 16 by differencing unit pairs and dividing by 2048. To see why this works, divide the perturbation by the local unit $o$. The trace in $L$ of every integral element is divisible by 8, by tracing first to $K$. In the norm expansion the mixed quadratic coefficient is $\operatorname{Tr}(a)\operatorname{Tr}(b)-\operatorname{Tr}(ab)$, hence divisible by 8. The cubic coefficient on any whole direction $a$ is

$$\big(\operatorname{Tr}(a)^3-3\operatorname{Tr}(a)\operatorname{Tr}(a^2)+2\operatorname{Tr}(a^3)\big)/6,$$

also divisible by 8. Multiplying by $16^3$ kills that term modulo $2^{15}$. Degrees four and up vanish directly. All changes at step 16 are multiples of 128.

Group the $5^6$ choices of $y$ by the change divided by 128 modulo 16. For each of $5^{10}$ choices of $x$, one bucket has the required residue modulo 2048. A six-term dot product checks the next four bits. The worker packs six digits in base 1024, reversing one operand, so one unsigned multiply gives the needed low four bits of the middle coefficient. Even the largest convolution sum is at most $6\cdot15\cdot4=360$, preventing carries. Unsigned 64-bit arithmetic preserves all needed low bits. The worker evaluates the full norm modulo $2^{39}$ on survivors. The retained vectors go to exact integer replay by two different norm towers and two expressions for the factor residue.

| Sample | Positions represented | Full low-word norms after the 15-bit sieve | Retained | 95–102 bits | Signed primes | Cubic | Joint | CPU seconds |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Classes 0–32 | 5,035,400,390,625 | 19,077,302,871 | 1,141 | 734 | 73 | 22 | 0 | 1,064.07 |
| Classes 33–45 | 1,983,642,578,125 | 7,869,155,425 | 481 | 284 | 28 | 6 | 1 | 440.95 |

Class 0 was the pilot. The separate extension was set to stop at the first successful class or after class 128. Its single success is selected by that stopping rule. Of the 22 and 6 cubic passes, respectively 4 and 2 also had $5\parallel k$ and so could pass the fifth test. All 1,622 retained norms were distinct, including those outside the size band. Every in-band norm either failed the base-2 Fermat test or was certified prime with the predicted sign. There were no direct hits in either sample. The table counts positions implicit in the sieve, which is very different from testing seven trillion potential divisors.

The CPU totals include generation only, which favors this method. They exclude compilation and independent Python checks. The two accumulated worker wall times were 185.10 and 74.94 seconds on the local Mac with up to nine threads. On the first 5,000 outer indices of class 45 the optional audit checked all 4,687,475 bucket entries against the direct low bits, retaining 293,654. The pilot and final class also reproduced individually.

## Which method to use

Each control used three rows of 65,536 positions at **each** bit size from 95 through 102, totaling 1,572,864 positions per method. This matches size bands, with different distributions inside them. Timings are local CPU measurements under other concurrent work. The last comparison was added after the first three. All samples are exploratory.

- **Ordinary** scans consecutive odd $k$.
- **Centered** uses the [existing Gaussian lines](LINES.md), $q=(J+16y)^2+y^2$, with $y$ advancing by $2^{19}$ near the minimum.
- **Step 225** solves for a position modulo $9\cdot25$ with $3\parallel k$ and $5\parallel k$, uses different intercepts, then advances $y$ by $225\cdot2^{19}$. This preserves those exact valuations. Neither odd residue character is forced.
- **Complement** chooses $15\mid J$, $y\equiv-1\bmod15$ and a step of $15\cdot2^{19}$. Thus $q\equiv257y^2\equiv2\bmod15$. Neither 3 nor 5 can divide $k$. A composite $F_{33}\equiv2\bmod3$ must have a prime factor $2\bmod3$. This particular exponent and residue modulo 5 are additional restrictions. The construction covers a subset of that necessary branch.

| Method | After sieve | Signed primes | Cubic | Joint | Direct CPU s | Direct plus joint CPU s | Full CPU s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ordinary | 127,662 | 2,938 | 342 | 12 | 0.244 | 0.253 | 0.392 |
| Centered | 189,548 | 17,232 | 2,618 | 143 | 0.577 | 0.597 | 0.844 |
| Step 225 | 301,090 | 27,347 | 9,125 | 1,870 | 0.679 | 1.083 | 1.173 |
| Complement | 295,487 | 26,707 | 0 | 0 | 0.659 | 0.674 | 1.080 |

The three timed paths all include row setup, the sieve through $10^6$, checking bit range, and direct testing of survivors via Montgomery squaring and GMP. The middle path adds $r^{k/15}$ and the split test on eligible inputs. The last path classifies the intermediate signs as well. The latter two charge set insertion for all signed primes. Separate Python auditing, process launch and compilation are excluded. The driver compares every survivor to a base-4 replay by counts and a rolling hash. A second Python pass skips the sieve entirely and reconstructs every signed prime and its odd order. Counts agreed. No direct hits occurred.

With all classifications charged, step 225 produced about **1,594 joint passes per CPU second** versus **169** centered and **31** ordinary. Running just the direct and joint tests gave about 1,726, 239 and 47 respectively. For direct tests alone, ordinary sampling tested about 522,000 sieve survivors per CPU second versus 444,000 for step 225. The forward search produced only 0.021 cubic passes per CPU second in the initial sample, even with verification costs omitted.

## The odd part is the obstacle

The relevant denominator for the joint pass rate is the number of signed primes with $3\parallel k$ and $5\parallel k$, before either odd power test. The rates are similar when conditioned this way. The large improvement in passes per second comes chiefly from selecting candidates with the right $k$.

| Method | Eligible signed primes | Joint rate | Smallest $u$ | $u<2^{48}$ | Sign weight/s | Joint weight/s |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary | 192 | 6.25% | 293,872,732,618,431 | 0 | 2.10e−14 | 1.70e−15 |
| Centered | 1,967 | 7.27% | 10,846,463,518,143 | 6 | 5.81e−14 | 8.69e−15 |
| Step 225 | 27,347 | 6.84% | 23,830,885,317,759 | 23 | 6.44e−14 | 6.65e−14 |
| Complement | 0 | — | 148,749,381,141,227 | 4 | 6.94e−14 | 0 |
| Classes 0–32 | 12 | 0/12 | 8,662,227,430,831,799 | 0 | 1.11e−19 | 0 |
| Extension | 4 | 1/4 | 17,139,372,929,825,679 | 0 | 8.65e−20 | 1.42e−20 |

Weights implement [direction 64](HEXAGON.md). They sum $1/k$ over all signed primes or $15/k$ over joint passes and divide by full CPU seconds, using generation time alone for the vector rows. They are diagnostics under a uniform residual subgroup model. The joint and sign columns overlap and cannot be added. Even the nominal gain from removing 3 and 5 is only $15\times6.84\%\approx1.03$ on the selected progression, before extra test costs. There is no evidence here of an improved probability of finding an actual factor.

All **74,325** signed primes were distinct across these samples and different from the 96-bit seed. In every group the median $k/u$ was 1. The smallest $u$ came from the original centered lines at $q=49536844745396774036916142081$. There $k/u=16615=5\cdot3323$ while $u=3^2\cdot11\cdot2251\cdot48671807$. Even the smallest $u$ on step 225 still contains 3. Extremes in different sample sizes are exploratory and have no predictive value for nearby primes.

**Next research decision.** Keep step 225 for generating examples, and preserve ordinary coverage for the hunt. The prime above suggests a sharper experiment. For each new line, preselect one extra prime $\ell\parallel k$ or avoid it, and measure the conditional $\ell$th-power pass rate among signed primes. Compare $\ell$ times that rate to 1 and charge the cost of qualifying the line and testing it. Repeat on unseen intercepts, including the complementary branch, before increasing the search budget. A mechanism predicting the odd character cheaply would change the calculation. Merely choosing another divisor of $k$ repeats the same cost. The exact $F_{33}$ residue remains the decisive test.

## Replay from the H1 root

The first two commands use Python's standard library. The remaining commands need a C++17 compiler for the generator, 64-bit GMP for the controls and SymPy for the optional complete odd-order audit. The 100-bit example is certified without SymPy. Use a fresh run directory.

The saved text rows contain class, outer index and sixteen signed coefficients. The replay sorts the worker output within each class before checking its digest. We rebuilt the worker and regenerated all 46 classes. Every vector and all per-class bucket, low-bit and retained counts matched. The no-sieve audit factors only the 64-bit $k$ of signed primes. It checks each returned prime factor and the product, then divides out factors while the corresponding power of $r^2$ is 1. The final $u$ gives 1, and $u/p$ fails for every prime $p\mid u$. The receipt records a digest of the resulting sorted prime and order pairs for each group.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
