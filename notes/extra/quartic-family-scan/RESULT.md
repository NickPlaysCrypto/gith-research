# A quadratic-field test for the next four prime Fermat quartics

For each of the next four primes of the form p=a⁴+b⁴ after 257, the two-cover descent on the Flynn–Wetherell genus-two curve returned just the identity class. At 881 and 1297, the plus-sign elliptic cover gives an eight-point classification **conditional on that cover having rank one**. The data below do not prove that rank hypothesis for either coefficient.

| p | (a,b) | Selmer classes | Rank, plus root | Rank, minus root |
| --- | --- | --- | --- | --- |
| 337 | (3,4) | 1 | 3 | 2 |
| 641 | (2,5) | 1 | 2 | 2 |
| 881 | (4,5) | 1 | 1–3 | 2 |
| 1297 | (1,6) | 1 | 1–2 | 2 |

The 257 control returned the singleton identity. An additional test of the three rational elliptic curves associated with the binary quartics AB, AC and BC returned rank two for every coefficient in the table and for 257. See rational-quotients.m and response.

## The common field and the finite candidate

Use m=a²+b², w²=2p, and the genus-two model v²=ABC, with

    A=(a+b)²(u²+2)−4(m+ab)u
    B=(a−b)²(u²+2)+4(m−ab)u
    C=u²−2.

Both quadratic discriminants equal 8p. Their roots already lie in the same quadratic field K for the whole family. Choose α=(2(m+ab)+w)/(a+b)² and β=(−2(m−ab)+w)/(a−b)². For the singleton identity class, an affine rational point gives u−θ=q h² in the étale algebra. Multiplying the α and β components and the norm of the third component kills the rational scalar modulo squares. This gives a K-point on y²=(u−α)(u−β)C. The conjugate choice for β gives the minus-root rank column.

Here is why the same finite abscissa recurs. Put d=α−β and e=d(α²−2) and use the paper's Weierstrass model with map π=α+e/X. The poles are P=(0,e) and −P. The rational two-torsion point T above β has X-coordinate −(α²−2). The addition formula gives X(±P+T)=−d(α+β). Therefore both translates have image

    k=(αβ+2)/(α+β)=2ab/m.

For the tested pairs the poles and translates are four distinct points. Substituting k into A,B,C gives (2p/m²) times ((a−b)²,(a+b)²,−1). Thus f(k)<0, excluding an affine point on the genus-two curve. The other conjugate choice gives k=m/(ab), where C=p/(ab)² fails the original square condition. These identities identify candidates; exhaustiveness requires a separate bound. Symbolic verification

## The two conditional conclusions

| p | Chabauty prime | N | Points found | Index condition I | Finite image |
| --- | --- | --- | --- | --- | --- |
| 881 | 53 | 4 | 4 | 8 | 40/41 |
| 1297 | 23 | 4 | 4 | 2 | 12/37 |

The scripts verified full order-two torsion, a rank-one subgroup containing it, and that neither torsion translate of the free generator is divisible by two in E(K). The pseudo Mordell–Weil success flag was false. **If the full rank is one**, the subgroup has finite odd index, coprime to I in both rows. The bound then covers E(K). The four displayed K-points exhaust all rational images; the finite image fails the square test. The original covering argument forces its exceptional chart s=0, hence the eight [±a:±b:1], [±b:±a:1]. If the rank exceeds one, that finite-index inference fails. 881 local certificate · 1297 local certificate

## Which rank calculation to pursue

The 2-isogenous models returned the same bounds. Their root numbers were −1 at 881 and +1 at 1297. The usual rank-parity prediction favors odd rank at 881 and even rank at 1297. Thus 881 is the first case to try to certify: odd rank still allows 3. At 1297, finding an independent second point would explain why the known subgroup looks conclusive but cannot establish the classification. The higher-effort isogeny calculation at 881 timed out after 150 seconds. No sharper upper bound was obtained. These predictions play no role in the conditional proof. 881 isogeny run · 1297 isogeny run

## Replay

[Flynn–Wetherell, §4](https://people.maths.ox.ac.uk/flynn/arts/art17.pdf) · [Coefficient-257 paper and verifier](https://github.com/NickPlaysCrypto/fermat-quartic-257/releases/tag/v1.0)

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../../VERIFY.md) for available replays.*
