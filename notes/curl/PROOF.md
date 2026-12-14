# Recovery from multiplicities

Local argument for review, 13 December 2026. Findings and checks

## 1. Convention and forward map

Use curvature +1 and the boundary orientation of the quaternion unit ball, with ordered basis \((1,i,j,k)\). Write \(p(a,b)x=axb^{-1}\) for the spin covering. The skew map of left multiplication by \(i\) represents the self-dual form \(1^*\wedge i^*+j^*\wedge k^*\). Right multiplication gives the opposite sign on the second plane. Equivalently, the left-invariant coframe on the unit sphere satisfies \(d\sigma_1=-2\sigma_2\wedge\sigma_3\) cyclically, so the surviving left-invariant triplet on a left quotient has curl −2. Reversing orientation swaps the signs. These conventions agree with the lab statement.

Let \(V_j=\mathrm{Sym}^j(\mathbb C^2)\), with spin-factor characters \(u_j(a)\) at fundamental trace \(a\). Here and below the letters for the two elements can also stand for their traces. The eigenvalue \(+k\), integer \(k\ge2\), uses the invariants in \(V_k\otimes V_{k-2}\), and \(-k\) exchanges factors. The central pair acts trivially. Complex dimensions equal real multiplicities.

Indeed [Christian Bär, Theorem 5.5](https://arxiv.org/pdf/1702.02044#page=14) gives the finite-group average of
\[
F_+(z;a,b)=\frac{a^2-1-abz+z^2}{D(z)},\qquad
D(z)=1-abz+(a^2+b^2-2)z^2-abz^3+z^4
\]
and its swap \(F_-\), with exponent \(k-2\). In the source formula substitute \(\chi_+=a^2-1,\chi_-=b^2-1\) and cancel \(1+z^2\). To check coefficients use \(u_0=1,u_1=a,u_{j+2}=a u_{j+1}-u_j\). The products \(u_{j+2}(a)u_j(b)\) satisfy the order-four recurrence with denominator \(D\) by multiplying the two pairs of characteristic roots. The first four coefficients after multiplying by \(D\) are \(a^2-1,-ab,1,0\). Polynomial identities extend through repeated roots. See also the previous character calculation.

Only identity has a fixed vector in the defining four-space, because the action is free. Thus \(\lim_{z\uparrow1}(1-z)^3F_+(z)=2/|\Gamma|\) for the averaged series, by the identity summand \((3-z)/(1-z)^3\). For the sum of both signs use 4 in the numerator. This recovers the order from the full data.

## 2. Noncyclic classification and the two weights

Use [Evan Wright, Proposition 3.2 and Remark 3.3](https://www.math.stonybrook.edu/alumni/2013-Evan-Wright.pdf#page=26) as an external classification. It works up to **O(4)** conjugacy. A cyclic action has both projections cyclic, so each sign has multiplicity 1 or 3 at absolute frequency 2. For noncyclic actions precisely one projection is noncyclic and the other is cyclic. Only the cyclic side contributes to its corresponding sign at 2, with multiplicity 1 or 3. This follows from the fixed axes of the adjoint actions. Thus the unsigned multiplicity at 2 is even exactly in the cyclic case. In the noncyclic case put the noncyclic projection on the left, swapping signs if needed. Which sign was absent retains the orientation, since swapping the two factors via quaternion conjugation reverses it.

For noncyclic actions the antipodal map belongs to the group. Work with projections into \(SO(3)\times SO(3)\), whose kernel from \(SO(4)\) is the antipodal pair. Only even frequencies survive. In the table \(H\) is the left rotation group, \(N\) is the order of the right subgroup paired with the left identity, and \(d\) is the common quotient order in the fiber product. The right rotation group has order \(dN\). The full acting group has order \(2|H|N\).

| \(H\) | Allowed \(N\) | \(d\) |
|---|---|---|
| Dihedral of order \(2b\), \(b\ge2\) | \((N,b)=1\) | 2 if N even, otherwise 1 |
| Tetrahedral T | N odd | 3 if 3 divides N, otherwise 1 |
| Octahedral O | \((N,6)=1\) | 1 |
| Icosahedral I | \((N,30)=1\) | 1 |

For clarity, in Wright’s index-two case the lifted cyclic order is \(4N\). Its central involution maps trivially to the common quotient, giving projected order \(2N\). In the index-three case the cyclic order is odd, equal to \(3N\). Each graph of quotient identifications is unique up to conjugacy. For odd \(b\) the only surjection to \(C_2\) has the rotations as kernel, and the tetrahedral map to \(C_3\) has Klein four kernel. Inverting the cyclic factor by a rotation realizes the other identification in the latter case. The table thus carries no unstated twist parameter. For a check of freeness, in the direct cases the rotational orders on the two sides are coprime. In linked cases an element outside the kernel on the left has order 2 or 3, respectively, and its matched right rotation has order divisible by 4 or 9. Kernel rotations on the two sides have coprime orders. Equal nontrivial rotation angles are impossible.

Let \(A_r\) count invariants of \(H\) in angular degree \(r\), i.e. in \(V_{2r}\). Averaging the rotation character \(1+2\sum_{j=1}^r\cos(j\theta)\) gives
\[
 A_r^D=\lfloor r/b\rfloor+[r\text{ even}],\qquad
 \sum A_r z^r=\frac{1+z^w}{(1-z^u)(1-z^v)}
\]
with \((u,v,w)=(3,4,6),(4,6,9),(6,10,15)\) for T, O, I. For explicit verification the rotation counts at orders 1, 2, 3, 4, 5 are respectively \((1,3,8,0,0),(1,9,8,6,0),(1,15,20,0,24)\). Split order five equally between the two angles. Sum \((1+z)/(1-2z\cos\theta+z^2)\) with those weights and divide by group size. These are also the [lab’s prior algebraic inputs](../../formal/sphere/EM004a_Proof.lean).

A right weight \(j\in[-t,t]\cap\mathbb Z\) can contribute only if \(N\mid j\). It contributes \(A_r\) when \(dN\mid j\) and otherwise a character multiplicity \(B_r\) of the common quotient. For linked D this is \(\lfloor r/b\rfloor+[r\text{ odd}]\) by subtracting \(A_r\) from the rotational kernel dimension. For linked T the two nontrivial characters are conjugate and equally frequent, giving \(B_r=((2r+1+3(-1)^r)/4-A_r)/2\) by the Klein four average. Set \(B_r=0\) for products. Therefore
\[
 W(r,t)=A_r+2 B_r\lfloor t/N\rfloor+2(A_r-B_r)\lfloor t/(dN)\rfloor.
\]
The two multiplicities at \(+2n,-2n\) are \(W(n,n-1),W(n-1,n)\).

## 3. Decode even without the signs

Write \(U_n\) for the sum at absolute frequency \(2n\). Since the nonzero weights pair, \(U_n\equiv A_n+A_{n-1}\pmod 2\). Start from \(A_0=1\). The first excess \(U_n>A_n+A_{n-1}\) occurs at **exactly** \(n=N\). There are no nonzero weights earlier. At that step only the negative side gains the pair \(\pm N\), and the gain is strictly positive:

* In product cases \(N=1\) uses \(A_0=1\). Otherwise \(N-1\) is even. For D this suffices. For T and O it is at least four and belongs to the semigroup generated by 4 and 6. For I the possibilities below 16 are 6, 10, 12. All even degrees from 16 on are generated by 6 and 10.
* Linked D has \(N-1\) odd, so \(B_{N-1}\ge1\). Linked T has \(N\equiv3\pmod6\), giving \(B_{N-1}=(N+3)/6\) by the character average.

To identify the left group before locating this excess, \(U_2>0\) singles out D. The other groups lack degree-two invariants and have no linked contribution this early. For D, the first \(r\ge2\) where the recovered parity departs from \([r\text{ even}]\) equals \(b\), including \(b=2\) where \(A_2=2\). Otherwise an odd \(A_3\) identifies T, then an odd \(A_4\) identifies O, leaving I. Recover \(N\) as above. The table determines linkage. Thus absolute frequencies through \(2\max(4,b,N)\), omitting \(b\) outside D, suffice on this input. The decoder can stop when both parameters appear.

It follows directly that the maximum first positive eigenvalue is 12, in exactly the earlier family of oriented icosahedral products. For T the linked weights are too late to create +4. D already contributes at +4. Every cyclic left projection contributes at +2. For I, no positive mode precedes +12, and the right weights there are −5 through 5. Thus the multiplicity is 11 at \(N=1\) and 1 otherwise. The first-excess proof gives the exact pairwise cutoff quoted in the overview.

## 4. Cyclic quotients via signed residues

Write a generator on \(\mathbb C^2\) as \((z_1,z_2)\mapsto(\zeta z_1,\zeta^s z_2)\), where \(q=|\Gamma|\), \(\zeta=e^{2\pi i/q}\) and \((s,q)=1\). Both exponents must be units by freeness. Choose the generator making the first one 1. Permuting the two complex coordinates preserves real orientation and replaces \(s\) by its inverse. Conjugating one coordinate reverses orientation and changes \(s\) to \(-s\). Orders 1, 2 are unique. For \(q>2\) the cases \(s=1,-1\) have multiplicities at \((+2,-2)\) respectively \((1,3),(3,1)\), detected immediately. All other cases have \((1,1)\) and \(q\ge5\).

Let \(\theta=2\pi/q\), \(c=\cos\theta>0\) and \(D_t=1-2z\cos t+z^2\). An element with plane angles \(u,v\) has spin angles \((v+u)/2,(v-u)/2\), since \(x=z_1+z_2 j\). Hence \(D=D_uD_v\) and the two numerators in §1 are
\[
 1+2\cos(u\pm v)-2z(\cos u+\cos v)+z^2.
\]
Near \(z=\zeta\) only the four elements of exponents \(\pm1,\pm s^{-1}\) contribute poles. They are distinct even when \(s=s^{-1}\ne\pm1\). For the averaged series put \(a_\pm= qD'_\theta(\zeta)\operatorname{Res}_{z=\zeta}F_\pm(z)\). Define
\[
 P(t)=\frac{(1,\sin t)}{c-\cos t},\qquad
 (U,V)=P(s\theta)+P(s^{-1}\theta).
\]
At the pole the second denominator is \(2\zeta(c-\cos t)\). Adding and subtracting the numerators, and counting the two elements for each angle, gives
\[
 a_++a_-=\frac{4c(1-\zeta^2)}{\zeta(1+\zeta^2)}(cU-2),\qquad
 a_+-a_-=-\frac{4\sin\theta}{\zeta} V.
\]
Both factors are nonzero. Thus the signed spectrum gives the sum of two points on
\(y^2=(1-c^2)x^2+2cx-1\). The points have positive first coordinate because the two angles are nonzero multiples of \(\theta\) other than \(\pm\theta\). Their midpoint cannot equal the center \((-c/(1-c^2),0)\). Reflecting this irreducible hyperbola in the midpoint and subtracting its equation from the original gives a nontrivial line. It intersects the hyperbola in at most two points. Consequently the unordered pair is determined, including a repeated point in the tangent case. Each point gives \(\cos t=c-1/x\) and \(\sin t=y/x\), recovering \(s\) up to inversion. This proves oriented recovery. A sign-symmetric spectrum therefore occurs exactly when \(s^2=-1\pmod q\), including orders 1 and 2.

**Shorter input at known order.** Subtract the identity and, if present, the antipodal summand from \(q F_\pm\) and call the result \(R_\pm\). For each remaining element no eigenvalue is \(\pm1\), and each is a q-th root with multiplicity at most two. Thus \(N_\pm=(1-z^q)^2R_\pm\) is polynomial of degree at most \(2q-2\). The summands satisfy \(F_+(1/z;g)=z^2-z^4F_-(z;g)\) by §1. Hence
\[
 z^{2q-2}N_+(1/z)=C(1-z^q)^2-z^2N_-(z)
\]
where \(C=q-1-[2\mid q]\), and likewise with signs exchanged. Coefficients through degree \(q-2\) of both numerators determine all higher coefficients by reflection. These require only frequencies 2 through \(q\). In fact the degree \(q-2\) coefficient can be omitted. Every higher coefficient is already fixed by the opposite series through degree \(q-3\), and \(N_\pm(1)=0\) by freeness forces the missing middle coefficient. Thus \(q-1\) suffices for \(q\ge5\). residues.py tests this reconstruction in finite fields using \(i\sin t\) as second coordinate. Unlike the real proof, a modular reduction can have a central midpoint. The script discards that prime and tries another.

## 5. Unsigned cyclic data and prior work

Let \(S_k\) count invariants in \(V_k\otimes V_k\), the scalar harmonic space of degree \(k\). For \(k\ge2\), the unsigned multiplicity at \(k\) is
\[
 S_k+S_{k-2}-4[q\mid k].
\]
Indeed subtract the two mixed tensor characters from the two diagonal ones. The result factors as \((u_k-u_{k-2})(a)(u_k-u_{k-2})(b)\), equal to \(2\cos(ku)+2\cos(kv)\). Averaging gives the displayed correction because both plane generators are units. Start at \(S_0=1,S_1=4[q=1]\). Classical scalar rigidity then gives the ordinary isometry class.

**Prior art and limits.** [Ikeda and Yamamoto](https://ir.library.osaka-u.ac.jp/repo/ouka/all/4811/ojm16_02_13.pdf) treated selected orders. [Ikeda’s appendix](https://ir.library.osaka-u.ac.jp/repo/ouka/all/5171/ojm17_01_08.pdf#page=18) covers the reduction to Yamamoto’s all-order lattice result. [Lauret and Linowitz, §4](https://nyjm.albany.edu/j/2024/30-31p.pdf#page=17) describe full scalar rigidity in dimension three. [Lauret, Miatello and Rossetti](https://arxiv.org/abs/1311.7167) and [Lauret, Proposition 2.2](https://arxiv.org/pdf/1703.03077#page=3) cover congruence lattices and Hodge spectra. Full one-form data include an exact component absent here. [Dowker, equation 25](https://arxiv.org/pdf/math/0601334#page=7) treats spin-one asymmetry. [Boldt](https://arxiv.org/abs/1504.03121) gives a related Dirac rigidity approach. [Aurich and Lustig](https://doi.org/10.1088/0264-9381/29/23/235028) analyze polyhedral products in cosmic topology. [Garoufalidis and Reid](https://arxiv.org/abs/1509.05309) study cusped hyperbolic examples in another geometric class. The limited search found no explicit match for the parity decoder or the signed pole inversion. A full priority search should include eta-invariant classifications and equivalent formulations via coexact forms. No novelty or publication claim is made.

## 6. Shorter input via the cyclotomic refinement

A second reader of §4 gave this further reduction. Fix \(q\ge5\), exclude the already identified homogeneous cases, and write \(e=[2\mid q], f=[q\equiv2\pmod4]\). Then frequencies through
\[
 K=\max\{2,\ q-1-e-(1+f)\varphi(q)/2\}
\]
suffice. Indeed each numerator is divisible by
\[
 B(z)=(1-z)^2(1+z)^{2e}\Phi_q(z)\Phi_{q/2}(z)^f,
\]
omitting the final factor when \(f=0\). At ±1 all remaining terms are regular. A primitive root of order \(q\) is at worst a simple pole by the four-element argument above. For twice an odd order the same is true at primitive roots of order \(q/2\). A repeated factor there would imply \(s\equiv\pm1\pmod{q/2}\), hence modulo \(q\) because \(s\) is odd. Each simple pole leaves a zero after multiplication by \((1-z^q)^2\).

From both signs through \(K\) the unknown consecutive coefficients of either numerator have indices \(K-1\) to \(2q-3-K\) by reciprocity. Their count is \(2q-1-2K<\deg B\). Write the known terms as \(P\) and the unknown terms as \(z^{K-1}G\). Then \(G\equiv-z^{1-K}P\pmod B\) determines the missing polynomial uniquely since \(B(0)=1\). shorter.py performs the completion over the integers followed by the modular conic decoder. For prime \(q\) this bound is \((q-1)/2\).

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*
