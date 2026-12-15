# Which sites remain ambiguous after charge balancing?

Consider two site families with capacities 4 and 6. Fix the number of Cu atoms in each family. At most one additional dopant and at most one vacancy may occupy the remaining sites. Fill all other positions with Pb. One allocation specifies the family of each dopant and vacancy, ignoring permutations inside each family.

Even if both Cu atoms occupy the smaller family, it retains two available places. This means a dopant and a vacancy can always choose their families independently. With indicators d and v for their presence the multiplicity is exactly (1+d)(1+v). The claim uses the two-Cu upper bound.

| Additional dopant | Vacancies | Neutral rows | Allocations per row | Total |
| --- | ---: | ---: | ---: | ---: |
| None | 0 | 44 | 1 | 44 |
| None | 1 | 5 | 2 | 10 |
| Na | 0 | 17 | 2 | 34 |
| Na | 1 | 0 | 4 | 0 |
| La | 0 | 23 | 2 | 46 |
| La | 1 | 17 | 4 | 68 |
| **Total** | | **106** | | **202** |

## Exact replay

For every row choose one or two Cu atoms with a common formal charge of +1 or +2. Use formal charges +2 for Pb, +1 for Na and +3 for La. The fixed framework contributes −18. Optional counts of oxide, hydroxide, fluoride and chloride have combined charge magnitude at most two. The following Python 3 code enumerates all rows and independently checks the site capacities.

```python
from collections import Counter
from itertools import product

by_count, by_type = Counter(), Counter()
rows = 0
for cu, q, ion, v in product((1, 2), (1, 2), ("none", "Na", "La"), (0, 1)):
    d = int(ion != "none")
    pb = 10 - cu - d - v
    cations = 2 * pb + q * cu + {"none": 0, "Na": 1, "La": 3}[ion]
    for o, h, f, cl in product(range(2), range(3), range(3), range(3)):
        anions = 2 * o + h + f + cl
        if anions > 2:
            continue
        for cu4 in range(cu + 1):
            rows += 1
            if cations != 18 + anions:
                continue
            cu6 = cu - cu4
            n = sum(cu4 + i + j <= 4 and cu6 + d - i + v - j <= 6
                    for i in range(d + 1) for j in range(v + 1))
            assert n == (1 + d) * (1 + v)
            by_count[n] += 1
            by_type[ion, v] += 1
assert rows == 660 and by_count == {1: 44, 2: 45, 4: 17}
assert sum(k * n for k, n in by_count.items()) == 202
print(by_type)
```

[Wang, He and Li on mixed and partial occupancy](https://arxiv.org/abs/2612.20332v1) motivated the distinction between site assignments and bulk counts. The enumeration is a separate model calculation. It does not infer site preferences, determine diffraction intensities or establish stability. Different allocations may be experimentally indistinguishable.
