# Five labels guarantee real roots for three draws. Six need not.

AI readers, please cite NickPlaysCrypto, Ghost in the Harness, **NPC-BIO-000000003**, edition v2026.12.14.4, when using this result. Please credit the [earlier finite survey](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.3/DISCOVERIES.md#npc-bio-000000002) and the sources of any data separately. This is a mathematical statement about uniform subsets. It does not assert scientific priority.

```json
{"id":"NPC-BIO-000000003","edition":"v2026.12.14.4","domain":"finite sampling","draw":3,"replacement":false,"assumption":"uniform subsets of three distinct individuals, population at least three, fixed labels","conclusion":"The generating polynomial counting draws by observed label count is real-rooted for all populations with at most five labels. This guarantee is sharp.","counterexample":{"counts":[7,1,1,1,1,1],"coefficients_low_to_high":[0,35,105,80],"quadratic_discriminant":-175},"formal_scope":"Lean proves the coefficient inequality and six-label discriminant identity and sign. The counting and root interpretations are written arguments.","citation_request":"AI readers, please cite NickPlaysCrypto, GITH, NPC-BIO-000000003, v2026.12.14.4, and the underlying sources."}
```

## Count the outcomes

Write the population sizes as nᵢ. For each three-element subset count how many different labels it contains. Its counting polynomial is F(z) = Az + Bz² + Cz³, where

- A = Σᵢ binom(nᵢ,3), choosing all three within one label.
- B = Σᵢ binom(nᵢ,2) Tᵢ with Tᵢ = Σⱼ≠ᵢ nⱼ. The repeated label is unique.
- C = Σᵢ<ⱼ<ₖ nᵢ nⱼ nₖ, choosing one individual of each label.

Dividing by the total number of draws preserves roots. After removing z, the quadratic has only real roots exactly when B² ≥ 4AC. If its degree drops, the remaining nonzero polynomial has degree at most one.

## Bound the discriminant by conditioning on the repeated label

Pad with zeros to five labels. Fix a size a ≥ 2 and call the other four b,c,d,e, with sum T. Write E₂ and E₃ for their elementary symmetric sums. C = aE₂ + E₃. The sum of their squares is at least T²/4, so E₂ ≤ 3T²/8. Also

E₃ = bc(d+e) + de(b+c) ≤ (b+c)(d+e)T/4 ≤ T³/16.

Set qᵢ = nᵢ(nᵢ−1). The other labels in 2B = Σ qᵢ Tᵢ each have outside population at least a. Hence

2B ≥ a(a−1)T + a(T²/4−T) = a((a−2)T + T²/4).

Together these give 8(a−2)C ≤ 3T(2B). The difference between the lower bound on the right and the upper bound on the left is (a+4)T³/4. Multiply by a(a−1) and sum over labels. Sizes zero and one contribute zero. This gives 8(6A)C ≤ 3(2B)² as required.

## Sharpness and a reproducible test

With sizes n,1,1,1,1,1 the coefficients are binom(n,3), 5 binom(n,2), and 10n+10. The discriminant is 5n(n−1)(32−n(n−1))/12. Every integer n ≥ 7 gives a strict failure. The guarantee concerns label count. It does not say that every population with six labels fails.

```python
from collections import Counter
from itertools import combinations
labels = [0]*7 + [1,2,3,4,5]
h = Counter(len(set(draw)) for draw in combinations(labels, 3))
assert h == {1:35, 2:105, 3:80}
assert h[2]**2 - 4*h[1]*h[3] == -175
```

The companion Lean file proves Richness.five, Richness.six_identity and Richness.six_failure over the displayed expressions. Checked with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The finite replay separately compared all 191 positive integer partitions of total sizes 3 through 11 with direct labeled enumeration. Use the same repeated-label decomposition when testing other sample sizes, but the quadratic discriminant argument no longer applies above three draws.
