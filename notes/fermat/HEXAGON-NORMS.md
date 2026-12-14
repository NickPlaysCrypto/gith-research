# A joint order test from the 48th cyclotomic polynomial

11 December 2026 • [Ranked research list](HEXAGON.md) • Exact checker • Prime certificates

**Scope.** This is our derivation prompted by the seven Hexagon readings. The papers do not state the joint Fermat search criterion below. The general arguments use the cited reciprocity results and await independent review. The integer checks are reproducible without a computer algebra system. We found no divisor of $F_{33}$ and make no claim of priority.

## The same prime must pass every test

For a prime $q=1+2^{38}k$ with $k$ odd, write $\operatorname{ord}_q(2)=2^v u$ with $u$ odd. Then $q\mid F_{33}$ exactly when $v=34$ and $u=1$. If $d\mid k$, then

$$2^{(q-1)/(32d)}=-1\bmod q\quad\Longleftrightarrow\quad v=34\text{ and }u\mid k/d.$$

Indeed the exponent is $2^{33}k/d$, with $k/d$ odd. The sign forces the order to divide twice the exponent but not the exponent. The reverse uses the unique element of order two in the prime field. For $d=15$ with $3\parallel k$ and $5\parallel k$ this single sign removes both primes from the order. The exact factor test is the case $d=k$. The intermediate tests buy something only when we can arrange them cheaply before testing the full population.

## A connection hidden in Table 9

Bhattacharjee §7.3 obtains $(p-n-1)(q-n-1)=n^2+n+1$. In the row $n=255=2^8-1$ the right side becomes $2^{16}-2^8+1=65281=97\cdot673$. It is $\Phi_{48}(2)$. More generally, at $n=2^{2^t}-1$ it is $\Phi_{3\cdot2^{t+1}}(2)$. This is an algebraic connection to the periods of roots of unity studied by Gauss. The multipliers in the totient extension are a separate question.

Take two coordinates instead of the fixed base 2. Set

$$Q(a,b)=a^{16}-a^8b^8+b^{16}=\frac{a^{24}+b^{24}}{a^8+b^8}.$$

**Proposed family.** Suppose $q=Q(a,b)$ is prime, $b\equiv6\bmod12$, $v_2(q-1)=38$, and $q\equiv4$ or $7\bmod9$. Then $v=34$ and $3\nmid u$.

1. **Cubic part.** With $x=a^8$, $y=b^8$, we have $q=(x-y/2)^2+27(y/6)^2$. By [Gauss's criterion as given by Berndt and Evans, p. 358](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10), 2 is a cube modulo $q$. Because $3\parallel q-1$, the order loses the full 3-part.
2. **An eight-coordinate image.** For $\eta=\zeta_{16}$ put $g=a^2-ab\eta+b^2\eta^2$. Multiplication by $a+b\eta$ gives $a^3+b^3\eta^3$. Since $\eta^3$ is also primitive, $N(g)=Q(a,b)$. This is the link to our [modulo-64 transfer argument](LOCAL-ENTROPY.md).
3. **Normalize signs.** The hypotheses imply that $a$ is odd and $a^{16}-1\equiv256\bmod512$ since $v_2(b)=1$. Factoring gives $v_2(a-1)+v_2(a+1)+3=8$. Change the sign of $a$ so that $a\equiv17\bmod32$. Then $a^2\bmod64$ and $ab\bmod64$ are determined by this class and $b\bmod64$. Changing the sign of $b$ leaves $Q$ unchanged and reduces the cases to eight.
4. **Transfer.** The checker proves that all eight seeds below have prime norm $1\bmod512$ and sign $2^{(q-1)/32}=-1\bmod q$. Each normalized $g$ agrees with its corresponding seed modulo 64. Our prior transfer rule therefore gives the same sign at every such prime norm. This step only needs $b\equiv2\bmod4$ and $q\equiv1\bmod512$. The seeds need not have the cubic property.

| Normalized $b$ | Signed seed $(a,b)$ | Normalized $b$ | Signed seed $(a,b)$ |
|---:|---|---:|---|
| 2 | $(113,-62)$ | 18 | $(-111,-82)$ |
| 6 | $(-143,-122)$ | 22 | $(81,-22)$ |
| 10 | $(17,-74)$ | 26 | $(49,-38)$ |
| 14 | $(17,-14)$ | 30 | $(-79,-94)$ |

For clarity, the transfer uses [local and global Artin reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf). Over $D=\mathbb Q(\eta)$, adjoining $\alpha=2^{1/32}$ gives an abelian extension of exponent dividing 16 because $\alpha^{16}=\sqrt2\in D$. It is unramified at every odd prime. A quotient of two congruent odd generators is locally a 16th power at 2 since every $1+64w$ admits four successive square roots by Hensel lifting. Global reciprocity on that quotient identifies the two Frobenius elements at the prime ideals. At prime norm $q\equiv1\bmod32$, Frobenius multiplies $\alpha$ by the root of unity reducing to $2^{(q-1)/32}$. The value $-1$ is independent of the embedding. This is additional input beyond the seven readings.

**A built-in limitation.** The prime norms here are always $1\bmod5$. Eighth powers modulo 5 are 0 or 1, and both coordinates cannot be multiples of 5. Substitution gives the claim. So 5 necessarily occurs in $k$. Nothing in the proof forces the fifth-power condition. The family is also confined to $q\equiv1\bmod3$. Keep the compulsory complementary branch.

## Two very different sizes

**Forward construction.** We scanned $b=6\bmod12$ up to $2^{24}$, lifting $a=17\bmod32$ one bit at a time until $Q\equiv1+2^{38}\bmod 2^{39}$. Adding $2^{j-4}$ to $a$ flips bit $j$ and preserves lower bits for $9\le j\le38$ by binomial expansion. Use the smaller magnitude of the representative and its negative modulo $2^{35}$. Require $0<a\le2^{24}$, $\gcd(a,b)=1$ and $q\equiv4,7\bmod9$. There are 534 pairs. All failed the exact $F_{33}$ congruence in both base-2 and base-4 replays. Fifteen passed $2^{q-1}=1\bmod q$, which alone does not prove primality.

Two examples have independent prime certificates in this packet.

| $a$ | $b$ | Bits | $v_3(q-1)$ | $v_5(q-1)$ | Tested sign |
|---:|---:|---:|---:|---:|---|
| 4,167,313 | 4,253,238 | 353 | 1 | 1 | $d=15$ passes |
| 7,392,913 | 5,379,798 | 365 | 1 | 3 | $d=3$ passes |

The first also loses the 5-part. The size cost overwhelms a factor of 15 in a model weighted by $1/k$. Use the family as a proof of compatibility.

**Reverse construction.** Position 4195, counted from zero, on our existing [38-center-3 line](LINES.md) gives

$$q_0=47210929063734535203669934081,\qquad k=15\cdot106213\cdot107803727351.$$

It is a 96-bit prime. It passes $d=15$ and fails $d=15\cdot106213$ and $d=15\cdot107803727351$. Both remaining factors are prime by trial division. Therefore
$$\boxed{\operatorname{ord}_{q_0}(2)=2^{34}\cdot11450157293131763}.$$
The two remaining primes are the **exact** obstruction for this example. The original line found the point. A new representation lets us study it.

## Sixteen coordinates and a lifting rule

Let $\zeta=\zeta_{48}$, $\omega=\zeta^{16}$ and $L=\mathbb Q(\zeta)$. A short vector $f$ in increasing powers $1,\zeta,\ldots,\zeta^{15}$ is

~~~text
(-37, 4, -5, -4, 4, -10, -15, 10, 6, 41, 9, -25, 13, 2, 24, 17).
~~~

We found it by reducing the lattice of polynomials vanishing at the primitive 48th root 37939627443281761800023873071 modulo $q_0$, using exact rational rounding in lattice reduction. Verification only needs integer arithmetic. Since $\zeta^8=1+\omega$, pair opposite roots three times over $\mathbb Z[\omega]$. The checker recovers

$$N_{L/\mathbb Q(\omega)}(f)=C+D\omega=247858725438096+90232653207785\omega.$$

Thus $N(f)=C^2-CD+D^2=q_0$. Since $6\mid C$ this gives $q_0=(D-C/2)^2+27(C/6)^2$. The same number has Gaussian coordinates $(-4047890260095,-217243052013584)$.

**What carries to another vector.** If $h\equiv f\bmod576$ coefficientwise and its norm $q$ is prime with $v_2(q-1)=38$, then the relative norms down to $\mathbb Q(\zeta_{16})$ agree modulo 64. They have rational prime norms, so the preceding transfer applies. The relative norms to $\mathbb Q(\omega)$ agree modulo 6 and $q\equiv q_0\equiv4\bmod9$. This gives the cubic property on the same prime. Nothing here forces the 5-part to disappear in every translate. The modulus $576=64\cdot9$ is sufficient and likely wasteful.

**Controlling the exact exponent.** Write $P=N_{L/\mathbb Q}$ as a polynomial on the sixteen integral coordinates. We checked that for zero-based axes

$$i\in\{0,1,2,5,6,8,9,11,12,13,14\}$$

the difference $P(f+576e_i)-P(f)$ equals $512\bmod1024$. On the five other axes the difference is zero modulo 1024. This means $\partial_i P(f)$ has valuation 3 on the eleven axes because $576^2$ vanishes modulo 1024. The same derivative valuation holds throughout the coefficient class modulo 576. Every first difference at step 576 is zero modulo 512, so every such translate starts with the right nine bits. For any of the eleven axes, adding $576\cdot 2^s e_i$ flips bit $9+s$ while preserving lower bits. Higher terms have valuation at least $12+2s$. This gives a deterministic lift through bit 38 on one coordinate. The resulting coordinate can be huge. **The open computational problem is to distribute the changes so the norm stays small.** A factorization of the vector itself would also disqualify its norm from being prime.

## An existing-line control

We reclassified the first $2^{17}$ positions in each of the three old centered rows at $e=38$. Require $3\parallel k$, $5\parallel k$ and the correct order valuation. The four columns indicate which of 3 and 5 have been eliminated from the order.

| Row | Neither | Only 3 | Only 5 | Both |
|---|---:|---:|---:|---:|
| 3 | 183 | 84 | 39 | 16 |
| 4 | 0 | 0 | 0 | 0 |
| 5 | 177 | 86 | 45 | 16 |

Row 4 never has $5\mid k$. The discriminant test in the previous study explains the zero. Counting all three rows as comparable opportunities would bias the analysis. These are reused positions and the selection is exploratory. Across rows 3 and 5 there are 32 joint passes among 646 eligible positions. This alone cannot establish an advantage over a random model.

## A separate consequence of the orbit viewpoint

**Bound for review.** If $F_{33}$ is composite, the fraction of units modulo $F_{33}$ that ever reach 1 under repeated squaring is at most $1/5425221848$. This uses no external search limit, no squarefreeness assumption and no randomness hypothesis.

Write $F_{33}=1+2^M$ with $M=2^{33}$. List its prime factors with multiplicity as $q_i=1+2^{e_i}k_i$, $i=1,\dots,r$, with $k_i$ odd. Put $E=\sum e_i$, $K=\prod k_i$, $B=2^{35}$. By Lucas's restriction $2^{e_i}\ge B$. Each $k_i\ge3$ because a prime $1+2^{e_i}$ would itself be a Fermat prime, impossible for a proper factor by pairwise coprimality. At least one $q_i\equiv2\bmod3$ since the product is $2\bmod3$, so at least one $k_i\ge5$.

The highest-degree term in the product is $2^E K$. All the nonempty proper subsets contribute positively because $r\ge2$. Therefore $M>E$, and the following **positive integer** is at least one.

$$1\le 2^{M-E}-K
=K\left(\prod_i\left(1+\frac1{q_i-1}\right)-1\right)-2^{-E}
<K\left(\left(1+\frac1{3B}\right)^r-1\right).$$

If $r\le19$, inverting the last bound gives $K>5425221847$. If $r\ge20$ then $K\ge5\cdot3^{19}=5811307335$. The first floor is reproducible with the integer expression below.

~~~python
b = 3*(1<<35)
assert b**19//((b+1)**19-b**19) == 5425221847
~~~

For an odd prime power $q^a$, the units form a cyclic group of size $2^e k q^{a-1}$. Exactly the subgroup of order $2^e$ reaches 1. By the Chinese remainder theorem the reciprocal of the desired fraction is $\prod_{q^a\parallel F_{33}}kq^{a-1}\ge K$, because $q\ge k$. This proves the bound. For a prime $F_{33}$ every unit reaches 1.

This distinction is striking but does not reduce the worst-case cost of testing an orbit. In particular, 2 already has exact order $2^{34}$ modulo $F_{33}$ by its defining equation. It always belongs to that exceptional subgroup. For a composite number, some other units may need many squarings to reveal that they never reach 1. Pépin's test remains the direct deterministic test here. The useful question is whether an independently computable statistic can recognize membership earlier.

## Replay

Run from H1. Omitting the box flag leaves the short certificates and the 96-bit example.


The support data supply integer witnesses, never trusted primality flags. For $n$ above 10,000, a witness $a$ has $a^{n-1}=1\bmod n$ and $\gcd(a^{(n-1)/p}-1,n)=1$ for each listed recursively certified prime $p$. Hence each prime divisor of $n$ is 1 modulo the product $F$ of the full listed prime powers in $n-1$. We require $n<F^3$. A composite would have exactly two factors $(1+Fx)(1+Fy)$, with $xy$ and $x+y$ both less than $F$. Indeed $xy<F$ and $x+y\le xy+1$, with equality to $F$ incompatible with $n<F^3$. The base-$F$ digits of $(n-1)/F$ give the product and sum, so a nonsquare or negative discriminant, or zero product, excludes this split. This is the simpler strict cube bound from [our earlier work](LINES.md), related to Hubbard's discussion of the Brillhart–Lehmer–Selfridge criterion. It is separate from the narrow Proth inequality.

To replay the axis and existing-line tables, run this from the directory containing the checker.

~~~python
from hexagon_check import eisenstein_norm, norm, trial, split
f = [-37,4,-5,-4,4,-10,-15,10,6,41,9,-25,13,2,24,17]
def P(v):
    c,d = eisenstein_norm(v)
    return c*c-c*d+d*d
print([(P([x+576*(i==j) for i,x in enumerate(f)])-P(f))%1024 for j in range(16)])
for row in (3,4,5):
    args = trial(38, 'center', row)
    counts = [0]*4
    for i in range(1<<17):
        q = norm(args, i)
        k = q >> 38
        if k%15 or k%9 == 0 or k%25 == 0:
            continue
        x = pow(2, (q-1)//480, q)
        if pow(x,15,q) == q-1 and not split(q):
            counts[(pow(x,5,q)==q-1)+2*(pow(x,3,q)==q-1)] += 1
    print(row, counts)
~~~

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
