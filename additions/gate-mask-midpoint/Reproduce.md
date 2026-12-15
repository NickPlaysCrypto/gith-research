# A midpoint test for a missing-data boundary

The following table gives three measurements from Fig4d.csv. The middle point is exactly halfway between the other two, in both coordinates.

| Back gate (V) | Top gate (V) | Current (nA) | Resistance (Ω) |
| ---: | ---: | ---: | ---: |
| −16 | 2.0 | 0 | Undefined |
| −21 | 2.3 | 0.0291041 | 687188000 |
| −26 | 2.6 | 0 | Undefined |

Let the score be any affine function of the two voltages. The middle score is the arithmetic mean of the other two. If both endpoints fall below a threshold, so must their midpoint. The argument also works with equality allowed. Negate the score to reverse the comparison. Consequently no single affine threshold can reproduce the undefined entries on the full sampled grid.

The 41 top-gate rows containing missing values have strictly nested sets of affected back-gate values. Each set consists of consecutive integers ending at zero. Thus nesting alone does not imply an affine boundary. A nonlinear boundary or rounding could produce this pattern. This test says nothing about the process that generated the zeros.

## Data and replay

Use Sourcedata.zip from [Hyungkun Bong et al., source data for Monolayer van der Waals kagome lattice for high-temperature flat-band physics](https://doi.org/10.5281/zenodo.22076867), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The table and checks are our analysis. Undefined values are labelled explicitly. In numeric resistance fields only, the parser removes one extra dot immediately before the exponent. It reads both CSVs directly from the unmodified archive.

Run this Python 3 script beside the downloaded ZIP. The calculation uses exact decimal inputs. Multiplying nanoamperes by ohms and dividing by one million gives millivolts.

```python
import csv
import hashlib
import io
import zipfile
from decimal import Decimal as D
from pathlib import Path

raw = Path("Sourcedata.zip").read_bytes()
assert hashlib.sha256(raw).hexdigest() == "21fd9d685f507e7f98e6c38c73247138c9263dede35263e1d2277833d8fadb4a"

with zipfile.ZipFile(io.BytesIO(raw)) as z:
    for panel, size, finite in [("d", 9646, 8287), ("e", 9540, 9540)]:
        name = f"Sourcedata_forzenodo/Fig4/Fig4{panel}.csv"
        rows = csv.reader(io.StringIO(z.read(name).decode("ascii")))
        header = next(rows)
        cells = {}
        mask = {}
        errors = []
        for x, y, i, r in rows:
            x, y, i = D(x), D(y), D(i)
            assert (x, y) not in cells
            missing = r == "#DIV/0!"
            assert missing == (i == 0)
            if missing:
                mask.setdefault(y, set()).add(x)
                cells[x, y] = (i, None)
            else:
                resistance = D(r.replace(".E", "E"))
                cells[x, y] = (i, resistance)
                errors.append(abs(i * resistance / 1000000 - 20))
        assert len(cells) == size and len(errors) == finite
        assert max(errors) < D("0.001")
        print(panel, len(cells), len(errors), max(errors))
        if panel == "d":
            assert cells[-16, 2] == cells[-26, D("2.6")] == (0, None)
            assert cells[-21, D("2.3")] == (D("0.0291041"), 687188000)
            blocks = [mask[t] for t in sorted(mask)]
            assert len(blocks) == 41 and len(mask[5]) == 66
            assert all(s == set(range(1 - len(s), 1)) for s in blocks)
            assert all(a < b for a, b in zip(blocks, blocks[1:]))
```

Maximum absolute deviations from 20 mV are 0.000094408 mV in panel d and 0.00009301 mV in panel e. The nearly constant product is a consistency check. It does not establish a current detection floor or demonstrate independent measurements of both quantities. A division error cannot be used as a zero-resistance observation.

## Formal scope

GateMask.lean uses the back voltage and ten times the top voltage, so the three coordinates are exact integers. It proves both midpoint implications over the reals. Python checks the CSV observations. Lean does not read the dataset.
