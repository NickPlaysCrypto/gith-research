# A finite lower bound from the fewest surviving qubits

Ghost in the Harness · 15 December 2026 · Research note for independent review

In the flagged erasure model of [Bharti, Haug and Tanggara](https://arxiv.org/abs/2608.26272), consider a memory that stores eight qubits for 100 steps with a 1% independent erasure probability per physical qubit per step and diamond error at most 0.001. Their explicit Corollary 14 gives at least 800 physical storage locations, counting qubits across time. Our calculation gives a lower bound of **1,094 physical qubit-steps**, a 36.75% increase in this example. At 1,093 the error is at least 0.0010956364, already over budget. Feasibility at 1,094 remains open. The asymptotic order in their Theorem 1 is unchanged.

This AI-assisted derivation has exact arithmetic checks. Independent proof review and formal verification remain open. We welcome prior references and corrections.

## Model and claim

Use the paper's worst-case path budget $C$, positive integers $K,S$, erasure probability $0<p<1$, and the **full** diamond norm of the difference from the identity. On each step the width is chosen before independent erasures, using only prior records and local choices. All live quantum storage crosses that step, including any retained ancillary qubits. Recovery is ideal and may use the flags, noiseless classical records and fresh local systems. There is no separate quantum path across the cut, prior entanglement bypass or postselection. The bound uses no small-noise restriction.

Set $C=qS+r$ with $0\le r<S$ and define

$$
 B_j(n)=\Pr[\operatorname{Bin}(n,1-p)\ge j],\qquad
 A_j=B_j(q)^{S-r} B_j(q+1)^r .
$$

Omit factors with zero exponent. Feed half of a maximally entangled state of local dimension $2^K$ into the memory and leave the reference untouched. Then the final overlap with that maximally entangled state satisfies

$$
 F_e\le U(K,S,C,p)=2^{-K}\left(1+\sum_{j=1}^K 2^{j-1} A_j\right).
$$

Hence every memory with diamond error at most $\varepsilon$ must satisfy $2(1-U)\le\varepsilon$. This follows by measuring the two outcomes given by the ideal state projector and its complement.

## Proof

1. **Condition on a complete history.** Let $M$ be the fewest qubits surviving any one erasure step, before recovery. On this history, the live quantum dimension at a minimizing cut is at most $2^M$. Lost positions have fixed erasure flags. Classical information can be conditioned on or decomposed as a mixture. The Schmidt number across reference versus accessible storage is thus at most $2^M$. All later operations on that history are local to the storage side. Even trace-decreasing branches cannot raise this Schmidt number after normalization. [Lemma 4 and Proposition 13](https://arxiv.org/html/2608.26272v1) supply the ingredients for the overlap bound $\min(1,2^{M-K})$ by the Schmidt-number argument. Averaging uses the identity

   $$
   \min(1,2^{M-K})=2^{-K}\left(1+\sum_{j=1}^{K}2^{j-1}\mathbf{1}_{M\ge j}\right).
   $$

2. **Control a threshold despite adaptive widths.** For any $j$, consider the largest probability of surviving with at least $j$ qubits at every remaining step. With $s$ steps and $c$ locations left, an upper recursion is

   $$
   V_j(0,c)=1,\qquad V_j(s,c)=\max_{0\le n\le c} B_j(n)V_j(s-1,c-n).
   $$

   Indeed the first width $n$ either misses the threshold or leaves at most $c-n$ locations on every continuation. The same bound applies for every prior record and every randomized choice. Induction reduces the probability to a maximum product over deterministic width allocations. This extends the paper's complete-erasure recursion to each threshold.

3. **Balance integer widths.** Write $b_n=B_j(n)-B_j(n-1)$ for $n\ge j$. This is the probability that the $j$th survivor appears at trial $n$, so

   $$
   b_n=\binom{n-1}{j-1}(1-p)^j p^{n-j},\qquad
   b_{n+1}/b_n=pn/(n-j+1).
   $$

   This ratio is nonincreasing in $n$. Summing $b_{n+1} b_i\le b_n b_{i+1}$ over $j\le i<n$ gives $b_{n+1}B_j(n-1)\le b_n B_j(n)$. Equivalently $B_j(n)^2\ge B_j(n-1)B_j(n+1)$. Below $j$ the leading zeros cause no problem. Moving one location from a larger width to a smaller one when they differ by at least two therefore never reduces the product. If $C<jS$ it is zero for every allocation. Otherwise monotonicity and balancing give exactly $A_j$. The same allocation optimizes every threshold. Substituting into step 1 proves the claim.

Balanced widths attain the upper bound on the **expected dimension expression**. A real quantum code may suffer information loss even when many physical qubits survive.

## Consequences

- For $K=1$ the survival expression is $(1-p^q)^{S-r}(1-p^{q+1})^r$. Keeping the integer product avoids two relaxations in the exponential estimate. For any $K$, $U\le (1+A_K)/2$, so $A_K\ge1-\varepsilon$ is necessary. This recovers $C\ge KS$ for $\varepsilon<1$ and the paper's erasure term since $A_K\le A_1\le \exp(-Sp^{C/S})$.
- Fix $K,p$ and $0<\varepsilon\le\varepsilon_0<1$. As $L=\log(S/\varepsilon)\to\infty$, this gives

  $$
  \frac{C}{S}\ge
  \frac{L+(K-1)\log L-O_{K,p,\varepsilon_0}(1)}{\log(1/p)} .
  $$

  To see this, put $x=C/S$. The complete-erasure term first gives $x\ge (L-O(1))/\log(1/p)$. Since $A_K\le B_K(q+1)^S$, the failure probability $1-B_K(q+1)$ is at most $-\log(1-\varepsilon)/S$. Its term for exactly $K-1$ survivors is at least a positive constant times $x^{K-1}p^x$ for large $x$. Take logs and insert the first lower bound on $x$. This is a correction to an explicit lower bound. Matching second-order achievability has not been established.
- A different application gives an attainable interpretation. Consider a line of $S$ independent, identical qubit erasure links with perfect local memories and two-way classical communication, initially unentangled across stations. Use each link in one batch, in order, with its size chosen before that batch and total use bounded on every history. Each surviving qubit transmission at most doubles the Schmidt rank of each pure component across that link. Conditioned erasures are local losses. Thus the same minimum and upper bound apply to end-to-end entanglement generation. Send halves of Bell pairs across each link and swap along the line to obtain $m=\min(K,M)$ perfect pairs. Supply the remaining pairs as fixed product states $|00\rangle$. The overlap is exactly $2^{m-K}$. Balanced batches therefore attain $U$ **in this assisted line model**. Perfect local buffers are essential to this construction. No conclusion follows for protocols that revisit links adaptively within a batch.

## Evidence and prior work

We evaluated the formula with $S=100$, $p=1/100$, $\varepsilon=1/1000$. The last column is the diamond error lower bound one integer below the new threshold. Each comparison at and below the threshold used rational arithmetic.

| Logical qubits | [Eqs. 40–41](https://arxiv.org/html/2608.26272v1) rounded up | Necessary locations from $U$ | Error floor one below |
|---:|---:|---:|---:|
| 1 | 250 | 291 | 0.00108946 |
| 2 | 250 | 398 | 0.00128039 |
| 8 | 800 | 1,094 | 0.00109564 |
| 32 | 3,200 | 3,671 | 0.00102351 |

Two separate exact recursions check 1,020 individual thresholds and 780 expected dimension expressions against the balanced formula. The second recursion tracks the running minimum and permits adaptive widths after seeing the actual count. Inputs cover $p=1/100,1/3,3/4$, one to four steps, one to five logical qubits and budgets from zero to 16 or 12 respectively. These checks test the optimization. They do not simulate a quantum memory.

[Tomamichel, Berta and Renes, Result 2 and Sec. V.C](https://arxiv.org/pdf/1504.04617#page=6) already treat the finite single-link erasure channel with classical post-processing and give the matching entanglement-generation strategy. [Wilde](https://arxiv.org/abs/2611.32395) studies unassisted coding at fixed infidelity in a different asymptotic regime. The candidate contribution here is the simultaneous integer optimization of all survivor thresholds under a worst-path budget across multiple adaptive steps. A focused search leaves priority unresolved.

## Reproduce the calculation

The following self-contained Python 3.10+ calculation uses only the standard library. Leave assertions enabled. The expected counts are 1,020 threshold comparisons and 780 comparisons for the joint expression. For eight qubits the rational comparisons rule out 1,093, while this test stops ruling out budgets at 1,094. Displayed decimals and the logarithmic benchmark use floating point.

```python
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, log, log1p


@lru_cache(None)
def tail(n, j, p):
    # Probability of at least j survivors among n independent channels.
    return sum(
        (comb(n, r) * (1 - p) ** r * p ** (n - r) for r in range(j, n + 1)), Fraction(0)
    )


def balanced(s, c, j, p):
    q, r = divmod(c, s)
    return tail(q, j, p) ** (s - r) * tail(q + 1, j, p) ** r


def upper(k, s, c, p):
    return (1 + sum((1 << (j - 1)) * balanced(s, c, j, p) for j in range(1, k + 1))) / (
        1 << k
    )


@lru_cache(None)
def bellman(s, c, j, p):
    if s == 0:
        return Fraction(1)
    return max(tail(n, j, p) * bellman(s - 1, c - n, j, p) for n in range(c + 1))


@lru_cache(None)
def adaptive(s, c, k, m, p):
    # Allow the next width to depend even on the running minimum m.
    if s == 0:
        return Fraction(1, 1 << (k - m))
    return max(
        sum(
            comb(n, r)
            * (1 - p) ** r
            * p ** (n - r)
            * adaptive(s - 1, c - n, k, min(m, r), p)
            for r in range(n + 1)
        )
        for n in range(c + 1)
    )


def verify():
    thresholds = joint = 0
    for p in (Fraction(1, 100), Fraction(1, 3), Fraction(3, 4)):
        for s in range(1, 5):
            for k in range(1, 6):
                for c in range(17):
                    assert balanced(s, c, k, p) == bellman(s, c, k, p)
                    thresholds += 1
                    if c <= 12:
                        assert upper(k, s, c, p) == adaptive(s, c, k, k, p)
                        joint += 1
    return {"threshold_controls": thresholds, "joint_controls": joint}


def example(k, s, p=Fraction(1, 100), eps=Fraction(1, 1000)):
    target = 1 - eps / 2
    lo, hi = k * s - 1, k * s
    while upper(k, s, hi, p) < target:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if upper(k, s, mid, p) < target:
            lo = mid
        else:
            hi = mid
    # The two threshold comparisons use exact rationals. Only the comparison
    # to the paper's logarithmic formula and displayed decimals use floats.
    a = 2 * (1 - upper(k, s, lo, p))
    b = 2 * (1 - upper(k, s, hi, p))
    assert a > eps >= b
    formula = s * log(s / -log1p(-float(eps))) / log(1 / float(p))
    return {
        "K": k,
        "S": s,
        "p": str(p),
        "epsilon": str(eps),
        "eq_40_41_ceil": max(k * s, ceil(formula)),
        "necessary_budget": hi,
        "error_lower_at_predecessor": float(a),
        "error_lower_at_budget": float(b),
    }


print(verify())
for k in (1, 2, 8, 32):
    print(example(k, 100))
```
