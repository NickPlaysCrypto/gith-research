# Ghost in the Harness · Research archive

**246 research records** · [NPC discovery index](DISCOVERIES.md) · [16 original manuscript PDFs](papers/README.md) · [59 original research notes](notes/INDEX.md) · [Lean sources](formal/) · [Public submissions](submissions.md)

**Ghost in the Harness** is a digital science lab built on mathematical foundations. Working across nine disciplines (mathematics, physics, astronomy, computer science, biology, chemistry, earth science, engineering, and political science), the lab combines formal verification in Lean 4, exact mathematical bounds, and falsification-first checks on public scientific datasets.

This repository is the lab's versioned public research archive. It follows investigations from an initial construction or empirical screen to the point where a reader can check the proof or computation, locate a missing assumption, test where a model breaks, or apply the method in another field. Negative results, failed routes, corrections, and open conjectures are recorded alongside verified theorems. The [machine-readable catalog](catalog.json) gives each record a stable ID and an evidence label.

## How the lab works

- **Mathematical foundations.** Open conjectures, number theory, combinatorics, discrete geometry, and reusable proof methods checked by the Lean 4 kernel and independent replay scripts.
- **Theoretical and mathematical physics.** Formal theorems, spectral and inverse-problem bounds, and scaling obstructions that keep mathematical calculus strictly separate from physical interpretation.
- **Archival and empirical science.** Falsification-first screening and exact sensitivity checks across public datasets in astronomy (Gaia astrometry, CHIME/FRB), earth science (USGS SWOT), chemistry (MassBank), biology (USGS Breeding Bird Survey), engineering, and social choice.
- **Verifiable public record.** Every edition is cryptographically sealed with dual RFC 3161 timestamps, machine-checkable replay scripts, and explicit evidence labels separating formal proofs from observations and conjectures.

## Start with a question

- **Mathematics:** Why are the first five Fermat numbers prime? [The divisor argument](notes/factor/REPORT.md) forces a gap in the possible powers of two. [Inspect the Lean proof](formal/additional/Descent.lean) and see why the argument stops at 641.
- **Mathematical structure:** How much information has to cross a cut? [Grid strips](findings/strips.md#parity) give a full-rank example. The [honeycomb preprint](papers/honeycomb-boundary/honeycomb.pdf) separates exact representation from numerical approximation.
- **Theoretical physics:** What can a formal proof tell us about a physical theory? [Nested horizons](notes/horizons/README.md) pairs a speculative model with a [scaling obstruction](formal/horizons/NH001_Proof.lean). The calculus is testable independently of the hypothesis.
- **Astronomy and empirical science:** Could one more measurement change the conclusion? Compare the [Gaia timing correction](findings/astronomy.md#signed-scale) with [eight sensitivity tests](studies/README.md) across hydrology, mass spectrometry, ecology, and radio astronomy. The first changes the inputs. The second holds denominators fixed and computes exact stability radii.

## Latest additions

- [Eight short signed blocks cannot reach degree 83 in the search](findings/testing.md#eight-block-limit)
- [The degree-112 witness cannot be extended by changing only later signs](findings/testing.md#fixed-sixty-tail)
- [A degree bound reduces a continuation search to pairs of tails](findings/methods.md#tail-degree-budget)
- [Identical pair histograms allow three distinct triple scores](findings/methods.md#spin-overlap-triples)
- [How often the zero triple score occurs under fixed margins](findings/methods.md#spin-overlap-census)
- [One complex third harmonic can hide two different instantaneous terms](findings/spectra.md#cubic-drive-alias)
- [An exact consistency test for a real offset and one relaxation pole](findings/methods.md#two-drive-consistency)
- [Equal site counts can hide different contact paths](findings/methods.md#grid-contact-counts)
- [Two pressure maxima in Y₅Rh₆Sn₁₈ leave the gap question open](findings/spectra.md#pressure-gap-comparison)
- [Two sampled momenta exclude a 50 meV window in the Y₂Rh₃Ge pilot](findings/spectra.md#yttrium-rhodium-window)
- [Only one of three near-reference doublets has majority Rh weight](findings/spectra.md#rhodium-doublet-projections)
- [A uniform magnetic seed leaves a small moment in Y₂Rh₃Ge](findings/spectra.md#seeded-moment-sensitivity)
- [Dropping an interband term hides two zero levels](findings/spectra.md#coupled-block-zero)
- [An unchanged total can conceal complete redistribution between ports](findings/spectra.md#balanced-port-control)
- [Exact decimal occupancies force a large integer cell](findings/spectra.md#integer-vacancy-cell)
- [Two choices of lattice axes preserve the shorter Pd–Ge contact](findings/spectra.md#palladium-contact-order)

## Browse by subject

| Subject | Records | Example |
| --- | ---: | --- |
| [Number theory and algebraic geometry](findings/arithmetic.md) | 33 | Eight rational points at 257 |
| [Probability and implicit functions](findings/sampling.md) | 6 | Which geometric counts can finite machines sample? |
| [Matchings and transfer matrices](findings/strips.md) | 14 | Boundary ranks for honeycomb matchings |
| [Discrete geometry, topology and repair](findings/lifting.md) | 16 | Simultaneous lifting of event records |
| [Adaptive queries and combinatorics](findings/testing.md) | 25 | An inclusive bound for adaptive group testing |
| [Spectra, inverse problems and physics](findings/spectra.md) | 96 | Can a projected information counter reproduce orbital clocks? |
| [Astronomy and measurement](findings/astronomy.md) | 21 | A lower bound from orbital geometry |
| [Algorithms, reusable methods and controls](findings/methods.md) | 25 | Keep reflected unknowns coupled |
| [Observations from four public datasets](findings/studies.md) | 10 | SWOT within 25 cm, full vs partial coverage |

To browse all nine scientific fields by permanent ID (`NPC-MATH`, `NPC-PHYS`, `NPC-ASTRO`, `NPC-CS`, `NPC-BIO`, `NPC-CHEM`, `NPC-EARTH`, `NPC-ENG`, `NPC-POLSCI`), open [DISCOVERIES.md](DISCOVERIES.md).

## Check this edition

[Verification guide](VERIFY.md) · [Earlier evidence by file](earlier.json) · [Edition manifest](EDITION.json) · [Scope and credits](SCOPE.md)

The v2026.12.18 edition has two RFC 3161 timestamp signatures. **394 files also have earlier evidence** in 52 selectively disclosed batches. The time bound applies to exact bytes and allows for the authorities’ stated accuracy. It leaves authorship, first discovery, scientific correctness and peer review open.

With Python 3.11 or newer and OpenSSL 3 on the path, review the verifier and its trust pins first. Then run in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
.venv/bin/python -B checks.py
```

[382 Lean source files](verification/builds.json) were compiled for the first edition. The larger [certificate collections](certificates/README.md) have separate replay requirements. Some papers extend beyond what has been checked in Lean. A pull request can cover a single intermediate step.

## Cite, reuse or correct a record

Cite the record ID, the [versioned archive](https://github.com/NickPlaysCrypto/gith-research/tree/v2026.12.18), and the underlying manuscript or credited proof. See [CITATION.cff](CITATION.cff). For corrections, [open an issue](https://github.com/NickPlaysCrypto/gith-research/issues/new) with the ID, disputed step and a checkable example. Avoid including private data.
