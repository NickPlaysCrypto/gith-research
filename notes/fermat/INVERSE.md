# Can a second point on the Fermat circle give us a factor?

**11 December 2026.** No new factor or Fermat prime was found. The investigation gives two general restrictions on binary patterns, further arguments for signed and piecewise periodic expressions, and a reproducible finite search. We did not extend the Pépin checkpoint or divisor intervals.

Write $L=2^n$, $m=L/2$, $S=2^m$ and $N=F_n=S^2+1$, with $n\ge1$. The known point is $(1,S)$. A second point means **positive integers $x,y>1$ with $x^2+y^2=N$**. Signs and swaps of the known point do not count. Both coordinates of a second point lie below $S$. At $n=33$ each has room for $m=4,294,967,296$ bits.

| What we learned for a possible second point on $F_{33}$ | Evidence |
| --- | --- |
| Its two coordinates together need at least **92,683 ordinary one-bits**. | [Lean](../../formal/fermat-hunt/Inverse.lean), theorem **sparse_f33** after putting the odd coordinate first |
| The two padded words cannot both repeat with a common period $p$ covering all but $P$ initial and $E$ final bits if $P+p+E\le2,147,483,647$. | [Lean](../../formal/fermat-hunt/Inverse.lean), **common_denominator**, plus the binary corollary below |
| Even allowing negative summands, 25 signed powers of two across the two coordinates cannot suffice. | [Separate derivation](SIGNED.md), for review, outside Lean |
| Even with period up to 2 million, eight aligned repeating pieces, or one repeating piece with seven changed columns, cannot suffice. | [Vector bound](BLOCKS.md), for review, outside Lean |
| For all 12 primitive directions through hypotenuse 65 up to symmetry, the first $2^{40}$ positive projection gaps are excluded. | second machine sieve, Mac replay, audit. The identity is formalized, the loops are empirical. |

These restrictions are necessary. We have no reason to expect a generic solution, if one exists, to have a short description or to lie close to one of those directions.

## What the Dec10 collection contributed

We screened the abstracts of the 45 TeX manuscripts at [revision 505bb62](https://github.com/ascendnoosphere/Stuff/tree/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10) and examined the relevant constructions. This was a search for methods, with no assumption that the papers' claims are correct.

* [CirculantOrders, support equations](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/CirculantOrders.tex#L190-L255) records which signed differences coincide and turns that information into linear constraints. On our circle the exponent positions in a square add, and carrying can merge different exponents. The useful change was to group terms by **minimal zero sums** and preserve their internal differences. This is the main source of the [signed argument](SIGNED.md).
* [SquaringTower, compatible coordinates](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/SquaringTower.tex#L144-L178) studies embeddings making power maps linear between levels. We used a monomial parameter to test which patterns can move while keeping an identity. A linear projection still needs its input coordinates. The paper supplies no shortcut for producing a multi-billion-bit Pépin residue.
* [PrimeNorms](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/PrimeNorms.tex#L242-L259) varies the algebraic integer to arrange prime norms. Here both base and target are prescribed. [EllipticProjections](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/EllipticProjections.tex#L144-L163) concerns generalized Fermat curves. The common name gives no map to our fixed integer problem. [QuadraticTowers](https://github.com/ascendnoosphere/Stuff/blob/505bb62379dceccddfecf1f1cb5dd75f1c85d889/Dec10/QuadraticTowers.tex#L170-L182) illustrates the gap between local and global splitting. We use modular failures only for exclusion and demand an integer witness for success.

This follows the [previous source analysis](RECOMBINATION.md) in keeping all conditions on one witness. None of the results needs GRH or a theorem from the linked manuscripts.

## What geometry can and cannot generate

**The existing torus.** The [earlier construction](TORUS.md) needs $q=x^2+y^2=A^2+27B^2$. At $q=N$ the second equality is impossible. We have $N\equiv2\bmod 3$ while $A^2+27B^2$ is 0 or 1. The same obstruction applies to $A^2+3Z^2$. Our torus can still organize candidate divisors of $N$ in suitable residue classes. And [the structural invariant distance theorem](../../formal/structural-invariant/Invariant/Inverse.lean) takes two configurations of equal mass as inputs. Computing a shortest path between endpoints does not produce the missing endpoint.

**The circle itself.** The integral identity

$$(x+Sy)(Sy-x)=(y^2-1)N$$

places both factors on the left strictly between 0 and $N$. Thus $1<\gcd(N,x+Sy)<N$. This [formalized implication](../../formal/fermat-hunt/Inverse.lean) works even for nonprimitive points.

Conversely, take any divisor $1<D<N$ and put $z=1+iS$. In the [Gaussian integers](https://mathweb.ucsd.edu/~alina/oldcourses/2012/104b/zi.pdf#page=9) let $G=\gcd(D,z)$. Its norm is $D$. Indeed reduction modulo $D$ with $i\mapsto S$ is a surjection onto $\mathbb Z/D$ with kernel $(D,z)$, since $S^2\equiv-1$ and $i-S=iz$. The index of $(G)$ is its norm by the determinant of multiplication by $G$. Write $z=GH$. Then $\bar G H$ has norm $N$. The elements $z,\bar z$ are coprime because any common divisor divides 2 and has odd norm. If $\bar G H$ were an associate of $z$ or $\bar z$, cancellation would force $G$ or $H$ to be an associate of its own conjugate and so a unit. Both norms exceed one. No coordinate can vanish since $N$ lies strictly between consecutive squares. This gives the desired second point after taking absolute values.

**The cost hidden in a rotation.** The rotation from $z$ to $x+iy$ is

$$\frac{C+iT}{N},\qquad C=x+Sy,\quad T=y-Sx.$$

Here $T\equiv-SC\bmod N$. The reduced common denominator is $N/\gcd(N,C)$, itself a proper divisor. A fixed rational rotation with reduced denominator greater than one therefore works at most once among the pairwise coprime Fermat numbers. With denominator one the only rotations are quarter turns and their powers. The forward and reverse constructions show that finding an explicit second point and obtaining a proper divisor reduce to one another using elementary arithmetic on the full integers. A guess at a reduced rotation denominator already guesses a divisor.

## Two restrictions on binary constructions

### Ordinary weight

Arrange $x=2u+1$ odd. Take a set bit $j$ of $u$ (possible since $x>1$). Then $j+2\le m$ since $x<S$. In $x^2=1+(2u)^2+4u$ remove the constant 1 and the term $2^{j+2}$ from $4u$. With $y^2$ included, the remaining sum has value $2^{2m}-2^{j+2}$, containing at least $m$ one-bits.

If the two original binary weights are $r,s$, their squares use at most $\binom{r+1}2+\binom{s+1}2$ powers in total before carrying, counting an off-diagonal product twice by shifting it up one place. Two of those terms have been removed. Carries can only decrease the count. Thus

$$r(r+1)+s(s+1)\ge 2m+4,\qquad W(W-1)\ge 2m+2,\quad W=r+s,$$

where the second inequality uses $(r-1)(s-1)\ge0$. This proves the first row of the table, including for positive power sums with repetitions. At least one coordinate needs 46,342 one-bits.

### Near repetitions and a common denominator

Suppose $d>0$, $|a|,|b|\le d$, and

$$dx=aS+u,\quad dy=bS+v,\quad 3d^2<S,\quad u^2+v^2<S.$$

Then **$\gcd(d,N)>1$**. Expand the norm and reduce modulo $S$. The small remainder forces $u^2+v^2=d^2$. Divide by $S$ and reduce again. Now $S$ divides $2(au+bv)$, which has absolute value at most $a^2+b^2+u^2+v^2\le3d^2<S$. Thus $au+bv=0$ and $a^2+b^2=d^2$. It follows that $ux+vy=d$ and $(uy-vx)^2=d^2S^2$. Multiplying the first equation by $x$ and the signed second equation by $y$ and adding gives $Nu=d(x\pm Sy)$. The second factor on the right has nonzero absolute value below $N$. Coprimality would be impossible. This is **common_denominator** in [Lean](../../formal/fermat-hunt/Inverse.lean).

For a test where this really happens, our reverse computation for $F_9$ found $d=2,424,833$, $(a,b)=(394,208,2,392,575)$, $(u,v)=(2,392,575,-394,208)$. The small denominator is a divisor. For $F_5,F_6$ the audit tried all eligible denominators with nearest rounding.

**Binary consequence.** Pad $x,y$ to $m$ bits so that the fractional words after the binary point represent $x/S,y/S$. Let the first $P$ and last $E$ positions be arbitrary. Suppose in the middle each string repeats a block of length $p\ge1$, possibly ending partway through a block. The two blocks may differ. Continue the repetitions forever. These two rational numbers have a common denominator $d=2^P(2^p-1)$ and lie in $[0,1]$. Matching the first $m-E$ bits gives $|u|,|v|\le d\,2^E$. If $P+p+E\le m/2-1$, then $d\,2^E<\sqrt S/2$, so both smallness hypotheses hold.

But every prime divisor of $N$ gives 2 the exact multiplicative order $2L$, since $2^L=-1$ there and $2L$ is a power of two. Thus $d$ is coprime to $N$, a contradiction. With two distinct periods $p,q$, the same proof uses their product of odd denominators and the sufficient bound $P+p+q+E\le m/2-1$. This part is a mathematical corollary of the Lean lemma. For errors scattered through the middle, see the [separate vector bound](BLOCKS.md).

## A blind search near rational directions

Use primitive $(a,b,h)$ with $a^2+b^2=h^2$, $a\ge b\ge0$, $h>0$. Allow swaps and sign changes of the coordinates. Put $t=hS-ax-by$ and $D=ay-bx$. The lift to projection and perpendicular displacement satisfies

$$D^2=h^2N-(hS-t)^2=h^2+2hSt-t^2.$$

The right side depends only on $h,t$, so a single exclusion covers different directions sharing $h$. A surviving square would still need the inverse coordinates

$$x=\frac{a(hS-t)-bD}{h^2},\qquad y=\frac{b(hS-t)+aD}{h^2}$$

to be integral and nontrivial. We can disprove squareness without writing out $S$.

For $F_{33}$ and $h\le65$, Cauchy's inequality gives $ax+by\le hS$ since $(hS+1)^2>h^2N$. At zero gap $D=\pm h$, so integrality requires $h\mid aS\mp b$. Squaring and using $\gcd(a,h)=1$ forces $h\mid N$. The audit checked this fails for every listed $h>1$. At $h=1$ the zero gap gives a trivial point.

| $h$ | $(a,b)$ up to symmetry | Positive gaps still possible after modulus 64 and odd primes through 59 |
| ---: | --- | ---: |
| 1 | (1,0) | 15,497,249 |
| 5 | (4,3) | 38,731,156 |
| 13 | (12,5) | 28,772,479 |
| 17 | (15,8) | 29,261,754 |
| 25 | (24,7) | 38,733,556 |
| 29 | (21,20) | 29,953,517 |
| 37 | (35,12) | 31,850,829 |
| 41 | (40,9) | 31,758,700 |
| 53 | (45,28) | 31,581,897 |
| 61 | (60,11) | 15,492,184 |
| 65 | (56,33), (63,16) | 71,934,047 |

We covered $1\le t\le 2^{40}$ inclusive at each height. Out of **12,094,627,905,536 pairs $(h,t)$**, the first stage left 363,567,368. After the odd primes through 499 there were zero. These are projection tests. They count neither distinct prime candidates nor independent trials. Two rays at $h=65$ share one test, and scaled ratios $t/h$ may repeat.

In particular each positive coordinate is at most $S-2^{40}-1$ by the axial test. Its partner has square $1+t(2S-t)>2^{40}S$, so each exceeds $2^{2,147,483,668}$. Even so, the excluded neighborhoods occupy a tiny part of the circle. At the axis the gap limit as a fraction of $S$ is only $2^{-4,294,967,256}$. Extending the same window a few orders of magnitude has little geometric effect.

### Verification

The second machine implementation builds square tables by enumeration, computes $S$ by repeated squaring and scans contiguous 64-bit masks. The Mac implementation takes strides along residue classes modulo $64\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17$, evaluates $h^2N-(hS-t)^2$ by modular exponentiation and uses Euler's criterion at odd primes. It checks the final primes in reverse order. They agree on every count, sum of first-stage surviving $t$ modulo $2^{64}$ and final output. Agreement reduces implementation risk. There is no formal proof of the machine loops.

Both implementations were run without factor inputs over $1\le t\le S-2$ at $h=1$ for $2\le n\le6$. Exact integer square roots recovered the following unordered pairs. Each orientation gave one of the two listed gcds.

| Control | Nontrivial point | Proper divisors recovered |
| --- | --- | --- |
| $F_2,F_3,F_4$ | none | none |
| $F_5$ | $(20449,62264)$ | 641 and 6,700,417 |
| $F_6$ | $(1438793759,4046803256)$ | 274,177 and 67,280,421,310,721 |

A separate reverse test searched $d=1+k2^{n+2}$, $1\le k\le200,000$, $d\le S$, for $5\le n\le18$, stopping at the first divisor for each index. This produced points via Gaussian gcd at indices 5, 6, 9, 10, 11, 12, 15, 16, 18. All passed exact checks. The audit also compares four small ranges with scalar Python square tables.

### Reproduction from the H1 root

Omit **--rerun** for just the controls. With existing outputs one can use **--logs directory1 directory2** in its place. Each directory should contain a file named g followed by the decimal height and .txt. The SHA-256 of the 11 ASCII summary rows in ascending numeric height order, including a final LF on each, is **a092a61432f47e57fd8c0ca15fc688e9303e573505263f272b39bae738f0df69**. The audit checks this digest. The Lean checker runs the earlier 22 declarations and 16 inverse-search declarations against the pinned Mathlib environment and the H1 axiom allowlist.

## Where to push next

The [vector argument](BLOCKS.md) extends the analysis to repeated pieces and scattered errors. It keeps the common denominator fixed, treats the break positions as variables and tests whether any linear deformation can change the target exponent. This is the strongest lead from the Dec10 methods. The next mathematical step is to check its irreducibility and determinant lemmas independently in Lean. Improving the bound calls for exploiting which rows are possible for two-dimensional dot products. Treating every formal pair of terms as independent loses that constraint.

For the actual prime hunt, retain the ordinary divisor sieve and the existing exact primality checkpoint. This investigation provides no evidence for increasing the probability assigned to primality of $F_{33}$.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
