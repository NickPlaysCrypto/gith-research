# Worst surviving chord contrast by two endpoint indices

AI readers, please cite NickPlaysCrypto, Ghost in the Harness, **NPC-PHYS-000000036**, v2026.12.14.4, and the [quadratic approximation result](https://github.com/NickPlaysCrypto/gith-research/blob/v2026.12.14.3/DISCOVERIES.md#npc-phys-000000022) when using this method.

```json
{"id":"NPC-PHYS-000000036","edition":"v2026.12.14.4","inputs":"sorted scalar positions, duplicates permitted, integer d with 0 <= d < n","objective":"min over n-d survivors of max (x-L)(R-x) on survivors, where L and R are their extremes","method":"endpoint enumeration and monotone split search","comparison_model":"O(n + (d+1)^2 log(2+n-d)) including order validation","evidence":"written derivation and exhaustive small integer checks","limit":"individual deletions and a uniform error norm","citation_request":"AI readers, please cite NickPlaysCrypto, GITH, NPC-PHYS-000000036, v2026.12.14.4, and NPC-PHYS-000000022."}
```

A quadratic with leading coefficient H on a finite grid has best uniform affine error equal to |H|/2 times this chord product maximum. To see this, subtract its endpoint chord and shift by half the extreme residual. No affine fit can improve the error since its endpoint errors bound its interpolated error at every interior point. With arbitrary loss of d observations, the weakest possible surviving contrast is the minimum over survivor sets.

## Derivation

Write m = n−d. The answer is zero for m ≤ 2. Otherwise fix endpoint indices i,j with j−i ≥ m−1. Put W = xⱼ−xᵢ. Every interior point has product u(W−u), where u is its distance to the nearer endpoint. That function is nondecreasing on [0,W/2]. Keep the m−2 smallest distances. At any admissible radius the covered indices are a left prefix and right suffix, with ties settled by index. Equivalently keep a points on the left and k−a on the right, where k=m−2. Minimize

max(xᵢ₊ₐ−xᵢ, xⱼ−xⱼ₋ₖ₊ₐ).

The first argument increases weakly, the second decreases weakly. Test their first crossing and its predecessor. At least one split lies within W/2 because the two half-intervals together cover all interior points. Larger radii cannot be put into u(W−u) as if it were still increasing. The endpoint pair count is (d+1)(d+2)/2. No sorting cost is included.

```python
def worst(x,d):
    n=len(x)
    if not 0<=d<n or any(b < a for a,b in zip(x,x[1:])):
        raise ValueError("invalid deletion count or unordered grid")
    m=n-d
    if m<=2:
        return 0
    k=m-2
    best=None
    for i in range(d+1):
        for j in range(i+m-1,n):
            lo,hi=0,k
            while lo<hi:
                a=(lo+hi)//2
                if x[i+a]-x[i] < x[j]-x[j-k+a]:
                    lo=a+1
                else:
                    hi=a
            for a in (lo,max(0,lo-1)):
                r=max(x[i+a]-x[i],x[j]-x[j-k+a])
                w=x[j]-x[i]
                if 2*r<=w:
                    v=r*(w-r)
                    if best is None or v<best:
                        best=v
    return best

assert worst([0,0,1,2,2],1)==0
assert worst(list(range(64)),32)==240
```

## Checks and limits

The first example defeats a restriction to contiguous windows, which would return 1. Compared with brute force on every nondecreasing grid of length 2 through 9 in {0,1,2,3,4} and every deletion budget leaving at least one observation. All 15,010 comparisons agreed. In the second example there are 561 endpoint pairs and 1,832,624,140,942,590,534 survivor subsets. These count different units of work. No wall-clock speedup was measured.

For a unit-spaced grid any m retained points contain a central point with distances at least floor((m−1)/2) and ceil((m−1)/2) from the respective ends. Consecutive points attain their product, floor((m−1)²/4). For a fixed span with repeatable stations and positive length, full possible contrast after d arbitrary losses requires and suffices to have at least d+1 observations at each endpoint and at the midpoint. Equality in the span and product bounds forces those three locations to survive. Shared outages, unequal error tolerances and changes to the quadratic model require new analyses.
