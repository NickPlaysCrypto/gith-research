# What the Alpöge–Claude proof audit suggests for Fermat numbers

**Decision.** Keep the existing contiguous factor sieve. Use intersecting representations to study why candidate divisors fail. The combined construction below removes one odd prime from the order under explicit hypotheses. The direct test found no divisor of $F_{33}$ in 1,666 additional positions. The primality question remains open.

## Reading the paper

[Askianakis, arXiv:2612.00887v1](https://arxiv.org/html/2612.00887v1) studies the original November 20 Lean release. The [earlier exposition](https://github.com/sdyy1990/riemann-hypothesis/blob/main/GRH_Proof_EN.pdf) used a different, streamlined edition. The comparison in §8.3 describes a change in which variables can be chosen and when. Even closely related editions can call for different theorems.

- **Evidence.** Of 58 retrospectively selected operations, the author located whole precedents for 48. Seven more had local derivations assembled from older ingredients. The earlier-source account still depends on a weighted prime-power bound. That limit concerns reconstruction from the literature. The selected cases cannot establish how frequently a model invents an idea. [Sections 3 and 8](https://arxiv.org/html/2612.00887v1#S3)
- **Preserve the exact conclusion.** In §4 an absolute excursion can have the wrong sign. Our analog is treating a large power of two in the order as if it determined the entire order. In §5 the sphere construction is useful because a particular weighted relation is forbidden while enough points remain. We have no corresponding inference from progression avoidance to Fermat divisibility. Discarding candidates on that basis would lose coverage. [Sections 4–5](https://arxiv.org/html/2612.00887v1#S4)
- **Use the same witness.** In §6 two estimates must apply on one admissible object. For us the two residue conditions must hold for the same prime $q$. Separate successful samples say little about their intersection. [Section 6](https://arxiv.org/html/2612.00887v1#S6)
- **Check what was missed.** Graph proximity helps locate arguments. Its value depends on the chosen projection. For a new proof, record the exact inputs and substitutions for each step and try to break them with a nearby example. [Sections 7–9](https://arxiv.org/html/2612.00887v1#S9)

The mathematics below is our application of that reading strategy. The paper supplies no Fermat-number criterion. No priority claim is made for the parametrizations.

## One prime, two conditions

For $q$ prime let $q-1=2^e k$ with $k$ odd, and write the order of 2 as $2^v u$ with $u$ odd. A divisor of $F_{33}$ requires $v=34$ and $u=1$. The [previous experiment](ORDER-MAP.md) forced $v=34$ by setting $q=x^2+t^2y^2$ with odd $y$ and $(e,t)$ equal to $(35,4)$ or $(36,8)$. The [quartic and octic criteria](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=18) justify this for primes.

Now take odd $b$ and set

$$2x=t^2+27b^2-y^2,\qquad q=x^2+t^2y^2=(x-t^2)^2+27(tb)^2.$$

The second form ensures that 2 is a cube by [Gauss's cubic criterion](https://mathweb.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10). Then the order divides $(q-1)/3$. If $3$ divides $q-1$ exactly once, this proves $3$ cannot divide $u$. If $9$ divides $q-1$, the same inference can fail. This restricted construction does not address $3\nmid k$, where the order is already coprime to 3.

The generator chooses the low bits of $b$ to make $q$ congruent to $1+2^e$ modulo $2^{e+1}$. Starting at 1 modulo 4, adding $2^{j-1}$ to $b$ flips bit $j$ of $q$ while preserving the lower bits, for $j\ge3$. This follows from expanding the square defining $x$ and then using that $x,b$ are odd. We take the smaller absolute representative modulo $2^e$. The sample uses odd $1\le y<2^{25}$, $1\le b\le10^7$ and $1.02\times10^{18}\le k<2.04\times10^{18}$. Only the emitted positions count. The emitted positions leave gaps and cover only some solutions of the identity.

| Condition on $q-1$ | Positions | Prime $q$ | Correct $v$ and 2 a cube | Also $3\nmid u$ | $u=1$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 divides once | 982 | 60 | 60 | 60 | 0 |
| 9 divides | 684 | 48 | 48 | 7 | 0 |

In the earlier two-square rows, 2 was a cubic residue for 130 of the 414 primes with exactly one factor of 3 in $q-1$. The new rows force this for all 60. The samples differ in size and coefficient range. This comparison measures a necessary condition only. For the 60, even the smallest remaining odd part was **9,061,388,441,172,673**. Generating the 1,666 positions took 2.42 CPU seconds locally before primality or order checks. The generator is too sparse to displace the ordinary sieve.

## A failed extension and a repair

The first generator forces the odd coordinates to differ by $t^2$. Consider the actual $F_5$ divisor

$$6\,700\,417=409^2+2556^2=887^2+27\cdot468^2.$$

It has $e=7$, order 64 and $t=4$. Neither choice of sign gives a difference of 16. Allowing $x-A=h t^2$ recovers this case at $h=81$ with $A=-887$. This relaxation still misses many simultaneous representations.

For a more general construction write $q=x^2+(2w)^2=A^2+27(2c)^2$. For primes of interest $q\equiv1\pmod{16}$. The second form has odd $A$ and even last coordinate by reduction modulo 4. Choose the sign of $A$ so $d=(x-A)/2$ is odd. Rearranging gives

$$d\mid 27c^2-w^2,\qquad x=d+\frac{27c^2-w^2}{d}.$$

Conversely, this choice gives $q=(x-2d)^2+27(2c)^2$. Thus we can generate the two forms by divisors, with no fixed displacement. A prospective search must still impose the correct exponents, primality and the entire odd-order condition. The parametrization covers simultaneous representations. It does not cover the whole Fermat divisor problem.

We replayed the previous 1,285 primes with $v=34$. Of the 629 with $3\mid k$, 214 had both forms. We recovered the second form by Euclidean descent from each square root of $-27$ modulo $q$ until the remainder $A$ satisfied $A^2\le q$, then checked whether $(q-A^2)/27$ was a square. The results agreed with the modular cube test for each prime.

| Earlier prime sample | Both forms | Fixed shift | Shift $ht^2$, second coordinate divisible by $t$ | Odd divisor $d$ |
| --- | ---: | ---: | ---: | ---: |
| 3 divides once | 130 | 0 | 51 | 130 |
| 9 divides | 84 | 0 | 28 | 84 |

The last column is retrospective recovery. The test that matters next is generating these pairs cheaply **before** knowing $q$. Benchmark on disjoint data and include the cost of finding divisors of $27c^2-w^2$. Screening $3\nmid k$ directly is an essential control. For the classical primality objective the independent Pépin path remains separate.

## Verification and reproduction

[Checks.lean](../../formal/fermat-hunt/Checks.lean) proves the joint identity for general integral shift $h$ and the order implication given a nonzero cube root and exactly one factor of 3. Substituting $t=1$, $h=2d$, $b=2c$, $y=2w$ gives the identity for the divisor construction. All 19 declarations passed the H1 axiom audit. The reciprocity criteria are cited inputs. The large integer counts and reconstruction are external computations.

Run from H1 with Clang, Python 3.11+, SymPy 1.14.0 and the pinned Mathlib checkout.

The audit checks source bounds, distinctness, both forms, two powers for divisibility, Lucas primality, exact orders against SymPy, the earlier comparison samples and 14 known factor controls. The input SHA-256 is `72177eead0cfe776b5376440a85caae99c976ff2ec98a043b32da40312af3df6`. The local representation replay is in `runs/fermat-recombination/recover.py`. Its core steps are below.

```text
For each earlier prime q with 3 dividing k, try both roots of -27 modulo q.
Run Euclidean descent as above. Keep a verified pair A,C with q = A² + 27 C².
Recover the odd x from q - t² y². Try both signs of A.
Count fixed if |x-A| = t² and t divides C.
Count flexible if t² divides x-A and t divides C.
Choose the sign with x-A = 2 mod 4. Set d=(x-A)/2, c=C/2, w=ty/2.
Require d odd, d dividing 27 c²-w² and x = d + (27 c²-w²)/d.
```

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
