# 64 avenues for the Fermat hunt from seven Hexagon readings

11 December 2026 • Search record • [Derivations, examples and replay](HEXAGON-NORMS.md)

**Start with 1–4.** A 96-bit prime from our previous search has a short vector in sixteen coordinates. It passes three tests on the same prime. This gives us a concrete way to ask whether the filters can be built into candidate generation. The remaining odd order is exactly $106213\cdot107803727351$, so the example is also a counterexample to treating three passes as a factor. No new Fermat prime or divisor of $F_{33}$ was found.

Use $F_m=2^{2^m}+1$, $q=1+2^e k$ prime with $k$ odd, and $\operatorname{ord}_q(2)=2^v u$ with $u$ odd. Our target $F_{33}$ requires $v=34$ and $u=1$. A candidate's order describes one element of a group. Primality of the entire Fermat number is a separate question.

## What transferred from each reading

The seven checksums matched. The supplied verifier reproduced the eight extension rows and 25 Proth witnesses. I read the arguments relevant to the search and inspected selected English articles in the 1,206-page Gauss edition. This was a targeted review. I did not audit every theorem, run the cited external Lean project or compare the three translations. Page numbers count from the first PDF page.

| Source and pages | Useful idea | Limit on the inference |
|---|---|---|
| [Bhattacharjee](https://hexagonmath.org/2610.00454v2), 17–21, 37–38 | Convert a two-prime completion to a divisor pair, then jump over empty residue windows. The 255 row contains the polynomial behind our proposed family. | The first five Fermat primes form an extension chain. Its failure at 641 does not preclude an isolated later prime. |
| [Venkat](https://hexagonmath.org/2611.00366v1), 4–5, 9–12 | Separate doubling chains and test whether a proposed argument survives artificial factor data. | Theorem 4.6 assumes compositeness. The bounded-depth barriers in §9 are explicitly sketched. |
| [Saso](https://hexagonmath.org/2611.01162v1), 2–5 | Isolate the contribution from powers of two and track the competing terms separately. | The size of unrelated Mersenne divisor counts cannot simply be dropped from an upper bound. |
| [Zhuk](https://hexagonmath.org/2611.00883v1), 1–4, 8–10 | Compare a marked orbit, an entire functional graph, its trace quotient and short cycles. Also inspect the one-zero-block integers. | A cycle away from the target can refute universal collapse while leaving the orbit of 2 untouched. |
| [Hubbard](https://hexagonmath.org/2611.00159v1), 2–7 | Partial factorizations of $q-1$ and a discriminant can give exact short prime certificates. | The simple Proth case requires $k<2^e$. A certificate for $q$ must be followed by a divisibility check. |
| [Krisman](https://hexagonmath.org/2612.01211v1), 2, 7–8, 11–14 | Propagate a numerator, denominator and exact error under squaring. Test for cancellation before using an approximant. | Irrationality exponent two for the infinite reciprocal sum gives no verdict on an individual denominator. |
| [Gauss, Alderliefste edition](https://hexagonmath.org/2612.00714v1), 725–736, 746–750, 762 | Organize roots into periods, move between period sizes and recover coefficients from power sums. | Article 365 explains constructibility. The modern norm and reciprocity arguments below are our extensions. |

## First eight, ranked

The numbers below identify experiments. Only the first eight are in priority order. The remaining entries are grouped by method. A check marked **started** has a numerical example or derivation in [the supporting note](HEXAGON-NORMS.md). The next step in each row remains a proposal.

| ID | Direction | First check and decision |
|---:|---|---|
| 1 | **Generate small joint norms. Started.** | Start at the 96-bit vector in $\mathbb Z[\zeta_{48}]$. Search for a second prime of 95–102 bits with $e=38$, the correct sign and $3\parallel k$ with 2 a cube. Count distinct norms. A new encoding of the seed does not count. |
| 2 | **Preserve only the relative norms needed.** | Replace equality of sixteen coordinates modulo 576 by a dyadic condition on the eight-coordinate relative norm and a cubic condition on two Eisenstein coordinates. Count accepted residue classes on reduced moduli before any large scan. |
| 3 | **Lift with several coordinates. Started.** | Eleven coordinate directions can each fix the next norm bit. Compare one-coordinate lifting with alternating two or more directions while minimizing the largest complex absolute value. Track final norm bits and success rate simultaneously. |
| 4 | **Benchmark the joint generator against a one-power test. Started.** | For $e=38$ and $3,5$ each dividing $k$ just once, the single test $2^{(q-1)/480}=-1\bmod q$ handles all three conditions. Compare generating them to testing them directly on the same size band. Include the much cheaper exact factor test as a baseline. |
| 5 | **Predict the fifth-power condition.** | Every prime in the two-coordinate $\Phi_{48}$ family has $5\mid k$. Compare examples passing and failing the fifth-power test at $5\parallel k$. Identify a sufficient condition from quintic reciprocity and try to break it on held-out primes. |
| 6 | **Keep a separate search at $q\equiv2\bmod3$.** | A composite $F_{33}$ has a factor in this class because $F_{33}\equiv2\bmod3$. The new cubic family misses it. In the original eight coordinates try $f\equiv1+\zeta_{16}\bmod3$ and retain the sign. Compare with $3\mid J$ Gaussian lines. |
| 7 | **Find the cheapest odd factor to remove.** | On the same centered lines compare $\ell=3,5,7,11,13$ at $\ell\parallel k$. For each, compare the remaining group size, cost of the extra condition and lost candidates. Promote only a gain that survives a new intercept set. |
| 8 | **Measure the historical depth anomaly conditional on the odd order.** | Revisit the 15 deep catalog factors. Match $e$, coefficient range, square status and search coverage. Use newly completed ranges for confirmation. A sample of ordinary primes answers a different question. |

## Cyclotomic fields and Gauss periods

| ID | Direction | First check |
|---:|---|---|
| 9 | **Recover the small vector independently.** | Start from each primitive 48th root modulo the 96-bit prime. Reduce the kernel lattice. Compare the number of prime ideals represented, conjugates, unit multiples and genuinely different norms. |
| 10 | **Reduce the modulus at 2.** | Test whether the sign is constant modulo 32, 16 or a power of $1-\zeta_{16}$ on admissible prime elements. One collision with opposite signs kills a proposed modulus. For a surviving modulus, prove it by local reciprocity. |
| 11 | **Use the eight seed classes as unit tests. Started.** | Recheck all eight normalized classes of $a^2-ab\eta+b^2\eta^2$ modulo 64. Vary $v_2(b)$ and locate the first failure of the proposed sign rule outside $2\parallel b$. |
| 12 | **Use the degree-eight image first.** | Given $g$ with the correct sign, try solving $U^2-UV+V^2=g$ over $\mathbb Z[\zeta_{16}]$. Enumerate reduced solutions for existing primes $1\bmod3$ and record local obstructions before computing full sixteen-dimensional norms. |
| 13 | **Exploit the degree-two image first.** | Start from $A+3B\sqrt{-3}$ of prime norm. Test which residues of this element occur as the relative norm to $\mathbb Q(\sqrt{-3})$ of short vectors satisfying the dyadic sign. Compare rejection with 12. |
| 14 | **Compress by units.** | On the 96-bit seed, multiply by explicit cyclotomic units and minimize the coefficient height. Check how often this changes an unacceptable coordinate size into an admissible one while the norm is fixed. |
| 15 | **Period sums for the cubic branch.** | Compute three period sums via the cubic period polynomial from Gauss's multiplication rules. Determine whether its coefficients recover the known cubic criterion with less work than modular powering. |
| 16 | **Period sums for the quintic branch.** | Derive a five-period resolvent for test primes $1\bmod5$. Compare the prediction to $2^{(q-1)/5}$. Stop if producing the periods already requires the desired discrete logarithm. |
| 17 | **Intersections at order 80.** | Use $L=\mathbb Q(\zeta_{80})$ to put the 16th and fifth roots of unity in one field. Work out the two relative norms on a sparse three-term element. Measure how much the degree increases typical candidate sizes. |
| 18 | **Intersections at order 240.** | Determine the smallest subfield or combination of relative norms retaining the 2-, 3- and 5-character data. First check that a proposed representation exists for the 96-bit control. Splitting alone does not imply a principal prime ideal. |
| 19 | **Generalize the two-term quotient.** | For $\ell=5,7$ test $(a^{8\ell}+b^{8\ell})/(a^8+b^8)$ at $\ell\mid b$. Compute compulsory factors of $q-1$ and compare $\ell$th power behavior of 2. Do not assume the proof for 3 transfers. |
| 20 | **Detect compulsory odd factors of the polynomial.** | For each small prime $p$, enumerate coprime residue pairs and the image of $Q(a,b)$ modulo $p$ and $p^2$. The known $p=5$ constraint is the first control. Classify unavoidable depths before ranking a family. |

## Gaussian lines, sieves and computation

| ID | Direction | First check |
|---:|---|---|
| 21 | **Map impossible rows before benchmarking. Started.** | For each slope and intercept, solve $q(z)=1\bmod\ell$ and its lifts modulo $\ell^2$. Reproduce why row 4 has no $5\mid k$ positions. Remove zero-opportunity rows from conditional comparisons. |
| 22 | **Generate prescribed odd valuations.** | Choose allowable $z$ modulo $9,25,49$ by CRT so $3,5,7$ have prescribed exact valuations in $k$. Compare advancing a progression to scanning and rejecting positions. |
| 23 | **Choose slopes using two different discriminants.** | Optimize the count of roots of both $q(z)=0$ and $q(z)=1$ at small primes. The first costs sieve positions. The second determines which power tests are possible. Verify predicted densities on unseen intercepts. |
| 24 | **Separate exclusion from forced residues.** | Compare $3\nmid k$, $3\parallel k$ with forced cube, and $9\mid k$ with only a cube guaranteed. Track $k$ after proven cancellations in each case. Never credit a factor of 9 for one cubic test. |
| 25 | **Build a local density model for norms.** | For the Gaussian, two-term and sixteen-coordinate families, compute exact root fractions modulo small primes. Check predicted sieve survival against fresh coefficient boxes before attributing gains to higher reciprocity. |
| 26 | **Split the norm expansion into low and high bits.** | Expand $P(f+2^j h)$ modulo $2^{39}$. Once quadratic corrections vanish, solve the remaining linear congruence with small signed coordinates. Compare recovered heights with single-axis lifting. |
| 27 | **Meet in the middle on the linear stage.** | Split sixteen coordinates into two sets of eight and hash their weighted sums modulo the remaining power of two. Replay every match using the full integer norm. Charge memory and duplicate work. |
| 28 | **Jump across empty coefficient windows.** | Apply Bhattacharjee's Lemma 4.3 when one free coordinate ranges in a modular arithmetic progression and the size constraint is an interval. Compare the returned first hit with exhaustive enumeration, including wraparound. |
| 29 | **Quotient by actual symmetries.** | Canonicalize sign, conjugacy and small unit actions before accepting a norm. Verify that deduplication preserves the complete set of primes in a small box. |
| 30 | **Re-evaluate exponent choice at equal size.** | Match candidate bit length across $e=35,36,38,41$. Report actual factor tests, qualifying primes, unique norms and conditional weight per second separately. Preserve the contiguous search ledger. |

## Orbits, collapse and short cycles

| ID | Direction | First check |
|---:|---|---|
| 31 | **Bound the exceptional subgroup. Started.** | [The product bound](HEXAGON-NORMS.md#a-separate-consequence-of-the-orbit-viewpoint) gives fewer than one in 5.4 billion collapsing units if $F_{33}$ is composite. Sharpen the bound using the distribution of $e_i$, then test against all complete $F_5$–$F_{11}$ factorizations. |
| 32 | **Separate a forced orbit from an independent one.** | Compare bases 2, 3, 5 and 7 on the known composites. Record the time to 1, to $-1$ and to the first repeated residue. Check that base 2 always belongs to the exceptional subgroup. |
| 33 | **Trace the residual order.** | For a qualifying prime set $R=-2^{2^{33}}\bmod q$, which has order $u$. Iterate $t\mapsto t^2-2$ from $R+R^{-1}$. The cycle length is the least positive $j$ with $2^j\equiv\pm1\bmod u$ for $u>1$. Compare with exact orders. |
| 34 | **Identify trace aliases.** | Enumerate distinct small odd orders that give the same trace period. Test which extra marked values separate them. A scalar period that collides cannot recover the order by itself. |
| 35 | **Split factors by mixed signs.** | On composite controls, find iterates whose residues have reached 1 at some prime factors and not others. Compute gcds with the whole number at each checkpoint and compare with the earliest time a proper split can exist. |
| 36 | **Construct short-cycle obstructions.** | Factor $V_{2^j}(t)-t$ for small $j$ in the Chebyshev trace coordinates. Test whether its nontrivial factors give cheaper rejection than direct powering on marked points. Exclude the target fixed point explicitly. |
| 37 | **Compare conjugate polynomial maps.** | Apply Zhuk's $g\circ h$ versus $h\circ g$ correspondence to squaring, inverse-pair traces and shifted Fermat orbits. Determine exactly which points merge and whether the transformed map costs fewer modular multiplications. |
| 38 | **Use binary one-zero-block candidates.** | For $2^n-1-2^s(2^j-1)$, the requirement $q\equiv1\bmod4$ forces $s=1$ when $n\ge3$. This gives $e=j+1$ and $k=2^{n-e}-1$. Enumerate the permitted lengths and test the cost of folding residues at this sparse modulus. |

## Exact completions, products and the earlier circle

| ID | Direction | First check |
|---:|---|---|
| 39 | **Generalize the Table 9 bridge. Started.** | For each $t$ compare the factors of $\Phi_{3\cdot2^{t+1}}(2)$ to the extension pairs at $2^{2^t}-1$. Explicitly distinguish the divisor of the auxiliary polynomial from a divisor of a Fermat number. |
| 40 | **Turn the split test into a wider certificate.** | Use known odd factors of $q-1$ as well as $2^e$ to push the certified range beyond the current $2^{102}$ bound. Find the smallest additional factor product needed per bit band. |
| 41 | **Use equal valuations in the two-prime case.** | If $F_m=pq$ with two odd primes, unequal valuations of $p-1,q-1$ would make the smaller one $2^m$, impossible. With equal $e$, test the carry $k_1+k_2\equiv0\bmod 2^e$ on $F_5$–$F_8$. |
| 42 | **Extend to several factors.** | The minimal $e_i$ must occur an even number of times in a composite Fermat product. Enumerate the allowed carries through four more bits and reject only multiplicity profiles that cannot lift. |
| 43 | **Exploit the real size constraint.** | Combine the high-degree product deficit in 31 with low-bit carries in 42. For each possible number of factors bound the sum of their exponents. Compare with the result of independent congruence tests. |
| 44 | **Jump across Yu's shift windows.** | In the fixed-base gcd identity, write $D=(2r+1+t)^2+t^2$ as a candidate factor times a cofactor. For fixed small cofactors, combine the two square-root classes with dyadic restrictions. Benchmark against testing every $r$. |
| 45 | **Recover both signs through one small modulus.** | Use the product of Yu's cofactors to screen $D$ first, split by sign only for a hit, and test batches of consecutive shifts via product trees. Account for the cost of reducing the Fermat residue modulo the product. |
| 46 | **Search for sparse relations among rotations.** | On [known circle points](INVERSE.md), compose two rational rotations and minimize the signed weight of the resulting numerator and denominator together. Check the [block obstruction](BLOCKS.md) before searching a family. |
| 47 | **Use near-misses as control data.** | Keep adjacent lattice points around each exact small circle solution. Identify which cheap tests reject them for a provable reason. A rule that rejects a genuine rotated solution must remain diagnostic. |

## Dyadic divisor counts and Mersenne comparisons

| ID | Direction | First check |
|---:|---|---|
| 48 | **Isolate the exact dyadic ratio.** | Write $T(s)=\tau(2^s-1)$. Verify $T(2^{a+1})/T(2^a)=\tau(F_a)$ on known factorizations. A useful new computation must determine the ratio without already knowing the factorization. |
| 49 | **Look for a one-sided certificate in Saso's inequality.** | To infer compositeness one would need a lower bound for the overall ratio exceeding $3+Q_A/P_A$ with an independent upper bound for the nuisance term. Measure how loose each bound is on known examples. |
| 50 | **Cancel the non-dyadic terms.** | Search for weighted differences of sums over nested index ranges which suppress nonpowers of two. Reject combinations that reconstruct only the individual unknown divisor count in 48. |
| 51 | **Exploit odd-index companions.** | For odd $r$, split $2^{r2^a}+1$ into $F_a$ and its companion. Their gcd is $\gcd(F_a,r)$ by substitution modulo $F_a$. Test whether independently factored companions give any extra information after this forced overlap is removed. |
| 52 | **Build an adversarial arithmetic model.** | Following Venkat §9, create small artificial factor data agreeing on sizes, bounded residue characters and orders up to a cutoff. See whether the proposed predictor distinguishes distributions engineered to have different odd components. |
| 53 | **Check divisor-lattice hypotheses numerically.** | For auxiliary norms and for $F_m$ itself, calculate $\log s/\log N$ for the available divisor modulus $s$. Apply residue-class divisor algorithms only where the required size inequality really holds. |
| 54 | **Compare complete and censored depth data.** | Rebuild Saso-style and Venkat-style summaries with the same exponent and coefficient limits. Separate exact factorizations, known partial factorizations and searched rectangles. Test the sensitivity to including Fermat primes themselves. |
| 55 | **Study repeated factors as an independent question.** | For each known $q\mid F_m$, compare the lift of the order modulo $q^2$ with the Wieferich congruence. Track whether a proposed argument breaks if a prime has multiplicity greater than one. |

## Reciprocal sums, proof and falsification

| ID | Direction | First check |
|---:|---|---|
| 56 | **Try to break the naïve reciprocal trick.** | The reduced denominator of $\sum_{j\le m}1/F_j$ is the product of the $F_j$ by pairwise coprimality. Verify the corresponding numerator is a unit modulo every factor. This rules out a direct denominator-cancellation shortcut. |
| 57 | **Compare two quadratic orbits.** | Couple $x^2-2x+2$ and $x^2+2x$ using the reciprocal identity in Krisman §1.1. Derive the finite boundary term exactly. Check whether a gcd with the next Fermat number survives after removing known identities. |
| 58 | **Lift Padé errors as modular probes.** | Implement the numerator, denominator and error recursion in Krisman §3.3 for low-degree seeds. Evaluate the errors modulo known factors and nearby primes of the same size. Test whether zeros convey anything beyond the defining orbit. |
| 59 | **Track determinant degeneracies at odd primes.** | Compute small Hankel determinants of the reciprocal series modulo 3, 5 and 7 and compare with characteristic two. A pattern visible only in characteristic two needs a separate transfer argument. |
| 60 | **Connect Pell units to the earlier torus.** | Iterate the unit $2+\sqrt3$ used in our [four-coordinate lift](TORUS.md). Compare the trace-doubling law in Krisman §6 to the torus unit orbit. Determine whether it provides a faster canonical representative of a fixed norm. |
| 61 | **Certify the search arithmetic in Lean.** | Start with the strict cube split lemma and the sign-with-divisor equivalence. Verify the 96-bit example and one composite split. Keep the unformalized class-field transfer as a separate obligation. |
| 62 | **Use deterministic witness bases.** | On $q\equiv2\bmod3$, test the base-3 witness implied by quadratic reciprocity. On the other branch use base 5 only in its nonsquare classes. Compare witness costs with an unrestricted search for a base. |
| 63 | **Audit the boundaries of every proposed shortcut.** | Replay $F_5$, $F_9$, the 96-bit two-prime obstruction and the prior eight-coordinate counterexample. Add a case where $9\mid k$ and 2 is a cube yet $3\mid u$. Require every claimed implication to survive all applicable controls. |
| 64 | **Decide whether to scale.** | Use fresh equal-bit windows, report distinct eligible primes and $\sum 1/k'$ per CPU second, with $k'$ the remaining group-size bound after proved cancellations. Compare to both ordinary and centered generation including setup and deduplication. Use direct factor hits as the decisive outcome. |

## Decision rule

The practical sequence is **21 → 4 → 2 → 26 → 27 → 1 → 64**. Start by measuring which residue classes a row actually reaches. Establish a cheap reference test. Relax the coordinate conditions, solve the remaining norm bits with small coefficients and compare the full cost. In parallel, 6 covers the branch the mixed cyclotomic field cannot see. For a proof-oriented investigation, start with 31, 41–43 and 61.

All count and weight comparisons are diagnostics. A proof of primality of $F_{33}$ needs its own criterion, and a smaller factor can be certified independently by the exact modular residue.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
