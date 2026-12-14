# Rational points on the coefficient-2657 quartic

We audit the candidate classification of the projective rational solutions of
\(X^4+Y^4=2657 Z^4\). The asserted eight points are the independent sign
choices and permutations of \([4:7:1]\). The covering calculation below
specializes [Flynn and Wetherell, §4](https://people.maths.ox.ac.uk/flynn/arts/art17.pdf).

## From the original quartic to the sextic

Take a primitive integral representative. Positivity rules out \(Z=0\).
A prime dividing both \(X,Y\) would divide \(Z\), even for the prime 2657,
by comparing fourth-power valuations. Thus \(X,Y\) are coprime. Fourth
powers modulo 16 show that \(Z\) is odd and exactly one of \(X,Y\) is odd.
Neither coordinate vanishes modulo 2657. The four roots of \(t^4=-1\)
there are \(\pm4/7,\pm7/4\), as follows from \(4^4+7^4=2657\) and their
distinct residues. Change the sign of \(Y\) so that \(X/Y\) is one of the
two positive-ratio choices. Put \(L=X^2+Y^2,\ M=XY\) and

\[
 U=(65L-56M)/2657,\qquad V=(28L-65M)/2657.
\]

Both numerators vanish modulo 2657 at each chosen ratio. Indeed
\(28t^2-65t+28=(7t-4)(4t-7)\); evaluating the other numerator at
\(4/7,7/4\) gives \(2657/49,2657/16\), respectively, after dividing by
\(Y^2\). Squaring the numerator matrix gives \(2657 I\), so
\(L=65U-56V, M=28U-65V\). Its norm identity gives
\(U^2-2V^2=(L^2-2M^2)/2657=Z^4\).

We have \(U>0\) since \(2|M|\le L\). Opposite parity of \(X,Y\) gives
\(U\equiv1\pmod4\) and \(V\) even. Thus \((U+Z^2)/2\) and
\((U-Z^2)/4\) are nonnegative integers of product \((V/2)^2\).
Any prime dividing both divides their sum with the second doubled,
which is \(U\), and divides \(V\). The inverse relations then force it
to divide \(M,L\), hence both \(X,Y\). They are therefore coprime squares
\(r^2,s^2\), with signs chosen so that \(2rs=V\). Consequently

\[
 (X+Y)^2=121(r^2+2s^2)-372rs,\quad
 (X-Y)^2=9(r^2+2s^2)+148rs,\quad Z^2=r^2-2s^2.
\]

For \(s=0\), \((X+Y)/Z=\pm11\) and \((X-Y)/Z=\pm3\). Restoring the initial
sign change produces exactly the asserted possibilities. All eight satisfy
the quartic. For \(s\ne0\), take \(u=r/s\) and \(v=(X+Y)(X-Y)Z/s^3\).
Then \(v^2=f(u)=A(u)B(u)C(u)\), with

\[
 A=121u^2-372u+242,\quad B=9u^2+148u+18,\quad C=u^2-2.
\]

## From the sextic to the elliptic cover

Over \(K=\mathbf Q(w), w^2=5314\), use \(\alpha=(186+w)/121\) and
\(\beta=(-74+w)/9\). The two quadratic discriminants are both
\(8\cdot2657\); the third factor generates \(\mathbf Q(\sqrt2)\).
The sextic is squarefree, has no rational root, and its leading coefficient
is \(33^2\). The étale algebra is \(K\times K\times\mathbf Q(\sqrt2)\).
The singleton identity output in the fake two-Selmer set implies that
\(u-\theta=q h^2\) in this algebra, for a rational nonzero \(q\).
Multiplying the first two components and the rational norm of the third
gives a square in \(K\), since the scalar contributes \(q^4\).
Thus every affine rational sextic point lifts to
\(y^2=(u-\alpha)(u-\beta)C(u)\).

Write \(d=\alpha-\beta, j=\alpha^2-2, e=dj\).
Set \(x=e/(u-\alpha)\), \(Y_E=ey/(u-\alpha)^2\). Substitution gives
\[
 Y_E^2=x^3+(j+2\alpha d)x^2+e(2\alpha+d)x+e^2.
\]
The projection is \(\pi=\alpha+e/x\). Its poles are \(\pm P=(0,\pm e)\);
the origin maps to the irrational value \(\alpha\). The branch
\(u=\alpha\) cannot be a rational sextic abscissa. The rational
two-torsion point is \(T=(-j,0)\). The chord formula gives
\(x(\pm P+T)=-d(\alpha+\beta)\) and
\(\pi(\pm P+T)=(\alpha\beta+2)/(\alpha+\beta)=56/65\).

At this finite value, \((A,B,C)=(47826,642994,-5314)/4225\).
The product is negative. Even the original single condition
\(C(u)=(Z/s)^2\) rules it out. Consequently proving that the two poles
and their translates exhaust the rational images proves the classification.

## Independent local checks

[check_local.py](check_local.py) exhaustively enumerates the reductions.
At \((5,w=2)\) the group has order 4, and at \((43,w=5)\) it has order
38. Both models have unit discriminant. Prime-to-residue-characteristic
torsion injects into each reduction; the other reduction excludes the
exceptional primes 5 and 43. The greatest common divisor is 2 and the
explicit point \(T\) realizes it. In particular \(P\) has infinite order.
At \((5,w=2)\) neither \(P\) nor \(P+T\) is a double. This independently
certifies that \(\langle P,T\rangle\) has odd index if the full rank is one.
The same checker establishes unit discriminant and unit \(e\) at **both**
places above each of 7 and 23. The model is integral there and the
fractional-linear map has unit determinant up to sign.

## Chabauty and the subgroup index

In fresh Magma V2.30-1 sessions the fake two-cover descent gave the singleton
identity. At each of 7 and 23, Chabauty returned upper bound 4, four attained
points and index condition 2. The two poles and the two copies of 56/65 were
checked by evaluating the extended map on the returned points. In particular
the subgroup used contains both poles and the torsion point. The pseudo
Mordell–Weil success flag was false. Its truth is unnecessary: rank one
makes the subgroup finite index, and the local check above makes the index
odd (a subgroup containing an odd-index subgroup also has odd index).
The Magma script independently tests nondivisibility of its actual generator
and the torsion translate. Thus either local-prime calculation applies to
the full group under the rank bound. The two primes share the same arithmetic
implementation. [Magma's elliptic Chabauty contract](https://docs.magma-maths.org/v2.30-1/ArithmeticGeometry/EllipticCurvesOverQAndNumberFields/over_anf.html)

The archived discovery inputs for stages (1,0), (3,7) and (3,23) match
their stored SHA-256 hashes. Each receipt reports successful and untruncated
output. Fresh arithmetic uses the specialized polynomials above and seed
2657. The classification also requires the identity descent and rational-image
exhaustion; testing the rank of an arbitrary member of the prime family
alone does not check these additional hypotheses.

## Rank evidence

A fresh specialized RankBounds call returns (1,1). A separate two-descent
gives six Selmer generators of order two, and five after removing the
rational torsion class, with 31 nonidentity two-covers. These dimensions
alone permit rank as high as five. The lower bound one also follows from
the elementary torsion computation above. The arithmetic verdict relies
on Magma for the upper bound, the singleton descent and elliptic Chabauty.

[The Magma descent interface](https://docs.magma-maths.org/v2.30-1/ArithmeticGeometry/EllipticCurvesOverQAndNumberFields/mordell-weil.html)
