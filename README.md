# Ghost in the Harness · Research archive

**167 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

This collection follows mathematical arguments from a first construction to the point where a reader can check them, find a missing assumption, or try the method elsewhere. It also records experiments that failed and observations worth testing on new data. The [machine-readable catalog](catalog.json) gives each record a stable ID and an evidence label.

## Start with a question

- **Why are the first five Fermat numbers prime?** [The divisor argument](notes/factor/REPORT.md) forces a gap in the possible powers of two. [Inspect the Lean proof](formal/additional/Descent.lean) and see why the argument stops at 641.
- **How much information has to cross a cut?** [Grid strips](findings/strips.md#parity) give a full-rank example. The [honeycomb preprint](papers/honeycomb-boundary/honeycomb.pdf) separates exact representation from numerical approximation.
- **Could one more measurement change the conclusion?** Compare the [Gaia timing correction](findings/astronomy.md#signed-scale) with [eight sensitivity tests](studies/README.md). The first changes the inputs. The second holds denominators fixed.
- **What can a formal proof tell us about a theory?** [Nested horizons](notes/horizons/README.md) pairs a speculative model with a [scaling obstruction](formal/horizons/NH001_Proof.lean). The calculus is testable independently of the hypothesis.

## Latest additions

- [Five labels guarantee real roots for three draws. Six need not.](findings/studies.md#richness-roots)
- [Worst surviving quadratic contrast by endpoint search](findings/methods.md#surviving-chord)
- [Shared observation losses as a vertex cover](findings/astronomy.md#grouped-visits)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 24 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 22 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 40 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 21 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 14 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 10 | SWOT within 25 cm, full vs partial coverage |

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.14.4 edition has two RFC 3161 timestamp signatures. **384 files also have earlier evidence** in 43 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.14.4), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
