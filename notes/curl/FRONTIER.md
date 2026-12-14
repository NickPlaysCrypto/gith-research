# How much of the spectrum is enough?

13 December 2026 · Local mathematical arguments and exact finite tests · [Hypotheses, classification and signed inversion](PROOF.md) · Erasure data · Prime data

Fix a **known** order q. Consider the unit round lens spaces L(q,s) with the orientation of the [draft](PROOF.md#4-cyclic-quotients-via-signed-residues). An observation at k is the pair of exact multiplicities at +k and −k, including zeros. The prefix starts at 2. Identify s with its multiplicative inverse, preserving orientation. Write T(q) for the least last frequency that distinguishes every pair of these classes.

## A sharper conjecture

For every prime \(p\ge5\),
\[
\boxed{T(p)=\lceil(p+3)/4\rceil.}
\]

The lower bound has a direct construction below. The upper bound remains open in this study. The [cyclotomic argument](PROOF.md#6-shorter-input-via-the-cyclotomic-refinement) gives \(T(p)\le(p-1)/2\). At p = 5003 the two numbers are 1252 and 2501. Do not apply the formula to composite orders. For example T(200) = 68.

### A pair that forces the lower bound

For nonhomogeneous parameters set \(u=(s+1)/(s-1)\) in the prime field. Inversion replaces u by −u. Choose the two slopes \(u=1/5,3/5\). They are distinct up to sign and each is outside \(0,\pm1\) for every prime at least 7. Equivalently the parameters s are −3/2 and −4.

By the character description, at +k count integer pairs \((a,b)\) of the same parity as k in the rectangle \(|a|\le k, |b|\le k-2\) with \(b\equiv ua\pmod p\). At −k transpose the rectangle. Indeed the spin weight condition is \((1+s)a+(1-s)b\equiv0\pmod{2p}\), and evenness is automatic. For \(u=d/5\) the integer \(5b-da\) is a multiple of **2p** by parity. In either rectangle its magnitude is at most \(8k-6\) for d = 1 or 3. This is strictly below 2p for every \(k<\lceil(p+3)/4\rceil\). Only points \((5t,dt)\) remain. Both values of d give the same number in each rectangle, since \(3|t|\le5|t|-2\) for nonzero t and their parities agree. This is a genuine collision of the full measured prefix.

At the proposed endpoint K and p at least 13, d = 1 still has \(6K-2<2p\). For d = 3 take \((a,b)=(-(K-2),K)\) in the negative rectangle when p is 1 modulo 4, and \((-K,K-2)\) in the positive rectangle when p is 3 modulo 4. Each gives \(5b-3a=2p\). The two spaces split exactly there. The small orders 5, 7 and 11 are covered by the exact table. At 5 the lower bound is immediate.

### How the second test works

For \(2\le k\le(p-1)/2\), let \(X_k(u)\) be the indicator that the unique residue of uk with the same parity as k in the interval [−p+1,p−1] has magnitude strictly below k. Use \(Y_k=X_k(1/u)\) and set both sequences to zero at 0 and 1. The signed +k multiplicity minus the +(k−2) multiplicity, treating frequencies below 2 as zero, is
\[
 [k=2]+2X_k+2Y_{k-2}.
\]
For −k exchange X and Y. Indeed the new strips have \(|a|=k\) or \(|b|=k-2\). Equality of the two absolute coordinates away from zero is excluded by \(u\ne\pm1\). Each nonempty strip contributes a pair except the origin. These triangular equations are invertible, so the first disagreement of the bit words is the first disagreement in the spectra. The two homogeneous classes are already distinct at k = 2. The h−1 slopes 2 through \(h=(p-1)/2\) exhaust the remaining classes. In sorted order the longest common prefix occurs between adjacent words.

* First algorithm directly buckets pairs of spin weights. It computed all 6,490 oriented classes at orders 5–200, grouping strictly by order. The prime pattern emerged on the first 44 primes in that range.
* Second algorithm scans the two boundary bits. The test plan and checksums were recorded locally before the larger run. It reproduced all 44 earlier prime cutoffs. **All 624 additional primes** from 211 through 5003 matched the conjecture across 774,768 oriented classes. In the combined prime test all 668 cutoffs agree. These are exhaustive comparisons within each listed prime, with a shared mathematical model and no outside verification.
* An upper-bound strategy is to reconstruct u up to sign from the two binary words. With the odd lift \(u=2t+1\) mod 2p, \(1\le t\le p-2\), the first bit is \(\lfloor(t+1)k/p\rfloor-\lfloor tk/p\rfloor\). It detects a fraction of denominator k between t/p and (t+1)/p. The second word uses \(-t/(2t+1)\bmod p\). Study indistinguishable intervals under this involution. A coincidence in **both** words through K for any two inequivalent slopes would refute the upper bound.

## Recovering one missing measurement

**Draft lemma.** At known q at least 5, paired readings at 2 through q distinguish all oriented lens classes even if any one frequency pair is erased and we know its index.

Take differences of the two numerator polynomials in [§4](PROOF.md#4-cyclic-quotients-via-signed-residues), denoted \(D_+,D_-\). Their degrees are at most \(2q-4\) and \(D_+(z)=-z^{2q-4}D_-(1/z)\) by subtracting the reciprocity equations. Both vanish to order at least two at 1 because the identity terms cancel and the other terms are regular there. A single missing pair at k leaves possible nonzero coefficients of \(D_+\) only at indices k−2 and 2q−2−k. A polynomial with at most two terms and a double root at 1 must vanish. Reciprocity and signed inversion finish the argument. For two nonhomogeneous classes even q−1 suffices with one erasure. The extra possible index is q−2. A three-term solution would have to be proportional to \(z^{k-2}(1-z^{q-k})^2\), which cannot vanish at a primitive q-th root as required in [§6](PROOF.md#6-shorter-input-via-the-cyclotomic-refinement).

**One arbitrary wrong pair.** Through 2q−2 even an unknown corruption can be corrected by minimum distance. Let d(k) be the vector of signed multiplicity differences of distinct classes and S swap its entries. For \(2\le k\le q-2\), reciprocity gives \(d(q+k)=2d(k)-S d(q-k)\). Choose a nonzero d(k) in this range using §6 or the homogeneous test. If k and q−k are distinct and both vectors are nonzero, the two later vectors cannot both vanish. If exactly one is nonzero then both later vectors differ from zero. For k=q/2 the matrix \(2I-S\) is invertible and the erasure lemma supplies another difference at or below q. Thus at least three positions differ in all cases.

For each order the CSV gives the shortest prefix at distance 1, 2 and 3 in columns exact, erasure and corruption, plus a pair of parameters attaining each cutoff. The distance_q column gives the minimum Hamming distance through q. It was exactly two at 7, 11, 14 and 22. Missing and incorrect readings therefore have different consequences. Frequency misassignment, unknown q or curvature, and an instrument unable to resolve multiplicities lie outside this result.

## Related problems

Compare [Lauret and Miatello on strong multiplicity one](https://arxiv.org/abs/1804.08288) for general representation multiplicities, [the scalar rigidity preprint listed by CVGMT](https://cvgmt.sns.it/paper/8220/) and [the working paper on natural spectra](https://www.cambridge.org/engage/coe/article-details/6add6f147cafcdd146bff205). The present question fixes dimension three, the signed coexact operator, exact order, a consecutive prefix and an oriented target. These distinctions are essential when comparing results. The search here did not establish priority.

## Further reduction

First-shell exclusion by a lattice determinant confines any counterexample at p ≥ 29 to a first occupied nonzero shell strictly above the cube root of 2p and at most the square root of 2p. The full sharp upper bound is open.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
